import JabinWang.FluidNormalization
import JabinWang.VortexSquare
import JabinWang.VortexProductLaw
import JabinWang.EmpiricalSquare

/-!
# Infinite pointwise velocity risk for unregularized viscous vortices
-/

namespace JabinWang
namespace Fluid

open MeasureTheory Set Filter SquareGreen
open scoped Topology

noncomputable section

variable {f g : Scalar} {u : Velocity} {σ t : ℝ} {z : Point}


open scoped ENNReal

variable {N : ℕ} {a Γ c τ T : ℝ} {r : Cell 2 → ℝ}
    {q : (Fin N → Cell 2) → ℝ}

/-- Reflection in a fixed observation point preserves the obstruction at
the pole. Both components fail to have a finite second moment. -/
theorem reflected_biot_not_memLp (hΓ : Γ ≠ 0) (i : Fin 2) (x : Cell 2) :
    ¬ MemLp (fun y => biot Γ i (x - y)) 2 (torusVolume 2) := by
  intro h
  let f (y : Cell 2) := biot Γ i (x - y) ^ 2
  have hk := (biot_integrable Γ).density i
  have hm : Measurable f :=
    (hk.measurable.comp (measurable_const.sub measurable_id)).pow_const _
  have hp (b : Fin 2 → ℤ) : Function.Periodic f (fun j => (b j : ℝ)) := by
    intro y
    simp only [f,sub_add_eq_sub_sub,(hk.periodic b).sub_eq]
  have hd : KernelDensity (fun (_ : Unit) φ => ∫ y, f y * φ y ∂torusVolume 2) () f :=
    ⟨hm,hp,h.integrable_sq,fun _ _ => rfl⟩
  have hα : Γ / (2 * Real.pi) ≠ 0 := div_ne_zero hΓ (by positivity)
  apply (isCorrection _).not_memLp hα i le_rfl
  refine (memLp_two_iff_integrable_sq hk.measurable.aestronglyMeasurable).mpr ?_
  simpa only [f, sub_sub_cancel] using hd.left x

/-- Use an extended integral so a nonintegrable square has value infinity. -/
def pointRisk (a : ℝ) (q : (Fin N → Cell 2) → ℝ) (i : Fin 2) (x : Cell 2) (b : ℝ) :=
  ∫⁻ X, ENNReal.ofReal (q X * (particleVelocity a i X x - b) ^ 2)
    ∂Measure.pi fun _ => torusVolume 2

theorem pointRisk_top (hN : 0 < N) (ha : a ≠ 0) (hc : 0 < c)
    (hq : ∀ᵐ X ∂Measure.pi (fun _ => torusVolume 2), c ≤ q X)
    (i : Fin 2) (x : Cell 2) (b : ℝ) : pointRisk a q i x b = ∞ :=
  empirical_square_top hN
    (((biot_integrable (1/a)).measurable i).comp (measurable_const.sub measurable_id))
    (reflected_biot_not_memLp (one_div_ne_zero ha) i x) hc hq b

theorem pointRisk_initial (hN : 0 < N) (ha : a ≠ 0) (hc : 0 < c) (hr : ∀ x, c ≤ r x)
    (hq : q =ᵐ[Measure.pi fun _ => torusVolume 2] productDensity N r)
    (i : Fin 2) (x : Cell 2) (b : ℝ) : pointRisk a q i x b = ∞ := by
  refine pointRisk_top hN ha (pow_pos hc N) ?_ i x b
  filter_upwards [hq] with X hX
  rw [hX,productDensity]
  simpa using (Finset.prod_le_prod (s := Finset.univ) (f := fun _ : Fin N => c)
    (g := fun j => r (X j)) (fun _ _ => hc.le) (fun j _ => hr (X j)))

/-- The obstruction already occurs at the initial time of each particle
solution, for any fixed point and any proposed deterministic target. -/
theorem pointRisk_product_law {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : Fin 2 → E} {ρ : ℝ → (Fin N → Cell 2) → ℝ}
    (hN : 0 < N) (ha : 0 < a) (hT : 0 ≤ T) (hc : 0 < c)
    (hr : SmoothReference (normalized u a) T c)
    (hρ : ProductLaw ρ e (normalized u a 0) (1/a) τ T)
    (i : Fin 2) (x : Cell 2) (b : ℝ) : pointRisk a (ρ 0) i x b = ∞ :=
  pointRisk_initial hN ha.ne' hc (hr.lower 0 (left_mem_Icc.mpr hT)) hρ.initial i x b

theorem particleVelocity_measurable (a : ℝ) (i : Fin 2) (x : Cell 2) :
    Measurable (fun X : Fin N → Cell 2 => particleVelocity a i X x) :=
  (Finset.measurable_fun_sum Finset.univ fun j _ =>
    ((biot_integrable (1/a)).measurable i).comp
      (measurable_const.sub (measurable_pi_apply j))).div_const _

/-- The extended integral agrees with the expectation under the law
with the specified density, whether finite or infinite. -/
theorem pointRisk_eq (a : ℝ) (hq : Measurable q)
    (i : Fin 2) (x : Cell 2) (b : ℝ) :
    pointRisk a q i x b =
      ∫⁻ X, ENNReal.ofReal ((particleVelocity a i X x - b) ^ 2)
        ∂lawOfDensity (Measure.pi fun _ => torusVolume 2) q := by
  rw [lawOfDensity, lintegral_withDensity_eq_lintegral_mul _ hq.ennreal_ofReal
    ((((particleVelocity_measurable _ _ _).sub_const b).pow_const 2).ennreal_ofReal)]
  unfold pointRisk
  exact lintegral_congr fun X => ENNReal.ofReal_mul' (sq_nonneg _)

end

end Fluid

end JabinWang
