import JabinWang.ExternalTests

/-!
# The external divergence on the fundamental cell

The essential supremum in Theorem 1 is computed on the half-open unit
cell. A countable family of translations gives the same bound for a
periodic lift on the full cover.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def divergenceSize (f : Cell d → ℝ) : ℝ :=
  (eLpNorm f ∞ (torusVolume d)).toReal

/-- A periodic representative of the weak divergence in L∞ on the torus. -/
structure BoundedDivergence (F : Cell d → E) (f : Cell d → ℝ) (e : Fin d → E) : Prop where
  measurable : StronglyMeasurable F
  periodic : ∀ b : Fin d → ℤ, Function.Periodic F (fun j => (b j : ℝ))
  div_measurable : Measurable f
  div_periodic : ∀ b : Fin d → ℤ, Function.Periodic f (fun j => (b j : ℝ))
  div_mem : MemLp f ∞ (torusVolume d)
  divergence : ∀ φ, PeriodicTest φ →
    Integrable (fun x => ∑ j, ⟪F x, e j⟫ * cellPartial j φ x) (torusVolume d) ∧
    (∫ x, f x * φ x ∂torusVolume d) =
      -(∫ x, ∑ j, ⟪F x, e j⟫ * cellPartial j φ x ∂torusVolume d)

variable {F : Cell d → E} {f : Cell d → ℝ} {e : Fin d → E}

/-- Lift an almost everywhere property of the values of a periodic function
from one fundamental cell to all its integer translates. -/
theorem periodic_ae_of_cell {p : ℝ → Prop}
    (hp : ∀ b : Fin d → ℤ, Function.Periodic f (fun j => (b j : ℝ)))
    (hb : ∀ᵐ x ∂torusVolume d, p (f x)) : ∀ᵐ x ∂volume, p (f x) := by
  let a := fun b : Fin d → ℤ => fun j => (b j : ℝ)
  have hall : ∀ᵐ x ∂volume, ∀ b : Fin d → ℤ,
      x - a b ∈ univ.pi (fun _ => Ico (0 : ℝ) 1) → p (f (x - a b)) :=
    ae_all_iff.mpr fun b => (measurePreserving_sub_right volume (a b)).quasiMeasurePreserving.ae
      (ae_imp_of_ae_restrict hb)
  filter_upwards [hall] with x hx
  let b := fun j => ⌊x j⌋
  have he : f (x - a b) = f x := (hp b).sub_eq x
  rw [← he]
  exact hx b fun j _ => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem periodic_ae_bound (hp : ∀ b : Fin d → ℤ, Function.Periodic f (fun j => (b j : ℝ)))
    {D : ℝ} (hb : ∀ᵐ x ∂torusVolume d, |f x| ≤ D) :
    ∀ᵐ x ∂volume, |f x| ≤ D :=
  periodic_ae_of_cell (p := fun y => |y| ≤ D) hp hb

theorem BoundedDivergence.distributional (h : BoundedDivergence F f e) :
    DistributionalDivergence F f e (divergenceSize f) := by
  refine ⟨h.measurable, h.periodic, h.div_measurable, periodic_ae_bound h.div_periodic ?_,
    h.divergence⟩
  have hb : ∀ᵐ x ∂torusVolume d, ‖f x‖ₑ ≤ eLpNorm f ∞ (torusVolume d) := by
    rw [eLpNorm_exponent_top]
    exact ae_le_eLpNormEssSup
  filter_upwards [hb] with x hx
  simpa only [divergenceSize, toReal_enorm', Real.norm_eq_abs] using
    ENNReal.toReal_mono h.div_mem.2.ne hx

end JabinWang
