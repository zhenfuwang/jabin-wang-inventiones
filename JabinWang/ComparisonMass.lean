import JabinWang.ComparisonApproximation
import JabinWang.CellShift

/-!
# Mass and lower bounds under time averaging and space-time smoothing
-/

namespace JabinWang

open MeasureTheory Set Filter InteractionFields
open scoped ENNReal Topology RealInnerProductSpace

namespace RoughReference

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {u w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {P Q : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s σ τ θ β K G B c M : ℝ}

open Inviscid

variable {p a b : ℝ × Cell d → ℝ} {g : ℝ → Fin d → Cell d → ℝ}
  {R₀ C L J : ℝ} {vₙ : ℕ → ℝ × Cell d → ℝ}
  {gₙ : ℕ → ℝ → Fin d → Cell d → ℝ}

open ContinuousLinearMap

theorem mass_average (hp : Continuous p)
    (hm : ∀ a, (∫ x, p (a,x) ∂torusVolume d) = 1) {h : ℝ} (hh : 0 < h) (a : ℝ) :
    (∫ x, timeAverage h p (a,x) ∂torusVolume d) = 1 := by
  have ht : PeriodicTest (fun _ : Cell d => (1 : ℝ)) := ⟨contDiff_const, fun _ _ => rfl⟩
  have he := average_pair hp.locallyIntegrable ht hh a
  simp only [mul_one, hm, intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul,
    inv_mul_cancel₀ hh.ne'] at he
  simpa using he

theorem lower_mollified (hp : RegularDensity p g c B C) (n : ℕ) (z : ℝ × Cell d) :
    c ≤ mollifiedTest p n z := by
  let φ := smallBump (ℝ × Cell d) n
  let μ := cellTimeVolume d
  have hi : Integrable (fun y => φ.normed μ y * p (z-y)) μ :=
    (φ.integrable_normed (μ := μ)).mul_of_top_left (memLp_top_of_bound (hp.continuous.measurable.comp
      ((measurable_const (a := z)).sub measurable_id)).aestronglyMeasurable B
        (ae_of_all _ fun _ => hp.bounded _))
  rw [mollifiedTest, smoothSeq, mollify, convolution_def]
  simp only [lsmul_apply, smul_eq_mul]
  have hle := integral_mono ((φ.integrable_normed (μ := μ)).mul_const c) hi
    (fun y => mul_le_mul_of_nonneg_left (hp.lower (z-y)) (φ.nonneg_normed y))
  rwa [integral_mul_const, φ.integral_normed, one_mul] at hle

/-- Every space-time translation used by the bump preserves the
cell mass. This avoids any renormalization of the logarithmic test. -/
theorem mass_mollified (hp : RegularDensity p g c B C)
    (hm : ∀ a, (∫ x, p (a,x) ∂torusVolume d) = 1) (n : ℕ) (a : ℝ) :
    (∫ x, mollifiedTest p n (a,x) ∂torusVolume d) = 1 := by
  let φ := smallBump (ℝ × Cell d) n
  let μ := cellTimeVolume d
  have hi : Integrable (fun z : Cell d × (ℝ × Cell d) =>
      φ.normed μ z.2 * p ((a,z.1) - z.2)) ((torusVolume d).prod μ) := by
    have hc : Continuous (fun z : Cell d × (ℝ × Cell d) => p ((a,z.1) - z.2)) := by
      exact hp.continuous.comp ((continuous_const.prodMk continuous_fst).sub continuous_snd)
    exact ((φ.integrable_normed (μ := μ)).comp_snd (torusVolume d)).mul_of_top_left
      (memLp_top_of_bound hc.aestronglyMeasurable B (ae_of_all _ fun _ => hp.bounded _))
  have he (y : ℝ × Cell d) : (∫ x, p ((a,x)-y) ∂torusVolume d) = 1 := by
    simpa only [sub_eq_add_neg] using
      (integral_cell_shift (hp.slices (a-y.1)).periodic (-y.2)).trans (hm (a-y.1))
  simp only [mollifiedTest, smoothSeq, mollify, convolution_def, lsmul_apply, smul_eq_mul]
  refine (integral_integral_swap hi).trans ?_
  simp only [integral_const_mul, he, mul_one]
  exact φ.integral_normed

end RoughReference

end JabinWang
