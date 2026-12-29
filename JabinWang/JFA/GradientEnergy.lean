import JabinWang.JFA.PhaseDifferential

/-!
# Exponential control of the full phase score

An affine lower bound, exact at the prescribed slope, handles both
mixing and passage to a limit. At a zero of a nonnegative function
its totalized Fréchet derivative is zero.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open scoped Topology

def expCost (p r : ℝ) := p * Real.exp (r / p)

theorem expCost_nonneg {p : ℝ} (hp : 0 ≤ p) (r : ℝ) : 0 ≤ expCost p r :=
  mul_nonneg hp (Real.exp_pos _).le

theorem expCost_tangent {p r : ℝ} (hp : 0 ≤ p) (hz : p = 0 → r = 0) (c : ℝ) :
    Real.exp c * ((1-c)*p + r) ≤ expCost p r := by
  rcases hp.eq_or_lt with h|h
  · simp [expCost,← h,hz h.symm]
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (r/p-c))
    (show 0 ≤ p * Real.exp c by positivity)
  rw [mul_assoc p (Real.exp c) (Real.exp _),← Real.exp_add,add_sub_cancel,
    show p * Real.exp c * (r/p-c+1) = Real.exp c * ((1-c)*p + r) by field_simp; ring] at he
  exact he

theorem expCost_exact {p r : ℝ} (hz : p = 0 → r = 0) :
    expCost p r = Real.exp (r/p) * ((1-r/p)*p + r) := by
  by_cases h : p = 0
  · simp [expCost,h,hz h]
  rw [sub_mul,div_mul_cancel₀ _ h,one_mul,sub_add_cancel,mul_comm,expCost]

theorem expCost_mix {I : Type*} [Fintype I] [Nonempty I]
    {p r : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hz : ∀ i, p i = 0 → r i = 0)
    {u : ℝ} (hu : (𝔼 i, p i) = 0 → u = 0) (hr : u ≤ 𝔼 i, r i) :
    expCost (𝔼 i, p i) u ≤ 𝔼 i, expCost (p i) (r i) := by
  let c := u / (𝔼 i, p i)
  rw [expCost_exact hu]
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hr) (Real.exp_pos c).le).trans ?_
  rw [Finset.mul_expect,← Finset.expect_add_distrib,Finset.mul_expect]
  exact Finset.expect_le_expect fun i _ => expCost_tangent (hp i) (hz i) c

theorem expCost_mono {p r s : ℝ} (hp : 0 ≤ p) (h : r ≤ s) :
    expCost p r ≤ expCost p s :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right h hp)) hp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {m : Measure E} {p : E → ℝ} {δ θ δ' : ℝ}

def energy (δ : ℝ) (p : E → ℝ) (x : E) := expCost (p x) (δ * ‖fderiv ℝ p x‖)

structure EnergyBound (m : Measure E) (p : E → ℝ) (δ θ : ℝ) : Prop where
  positive : 0 < δ
  integrable : Integrable (energy δ p) m
  bound : (∫ x, energy δ p x ∂m) ≤ θ

theorem energy_measurable (δ : ℝ) (hp : Continuous p) : Measurable (energy δ p) :=
  hp.measurable.mul (((measurable_const.mul (measurable_fderiv ℝ p).norm).div hp.measurable).exp)

omit [MeasurableSpace E] [BorelSpace E] in
theorem energy_lower (hn : ∀ x, 0 ≤ p x) (δ : ℝ) (x : E) :
    p x + δ * ‖fderiv ℝ p x‖ ≤ energy δ p x := by
  have he := expCost_tangent (r := δ * ‖fderiv ℝ p x‖) (hn x)
    (fun h => by rw [zero_derivative hn h,norm_zero,mul_zero]) 0
  simpa [energy] using he

namespace EnergyBound
variable (h : EnergyBound m p δ θ) (hp : Density m p)
include h hp

omit [BorelSpace E] in
theorem one_le : 1 ≤ θ := by
  rw [← hp.mass]
  exact (integral_mono hp.integrable h.integrable fun x =>
    (le_add_of_nonneg_right (mul_nonneg h.positive.le (norm_nonneg _))).trans
      (energy_lower hp.nonneg δ x)).trans h.bound

theorem mono (hc : Continuous p) (hd : 0 < δ') (hle : δ' ≤ δ) : EnergyBound m p δ' θ := by
  have he x : energy δ' p x ≤ energy δ p x := expCost_mono (hp.nonneg x)
    (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
  have hi : Integrable (energy δ' p) m := h.integrable.mono'
    (energy_measurable δ' hc).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (show 0 ≤ energy δ' p x from expCost_nonneg (hp.nonneg x) _)]
      exact he x)
  exact ⟨hd,hi,(integral_mono hi h.integrable he).trans h.bound⟩

theorem gradient :
    Integrable (fun x => ‖fderiv ℝ p x‖) m ∧ (∫ x, ‖fderiv ℝ p x‖ ∂m) ≤ θ / δ := by
  have he (x) : ‖fderiv ℝ p x‖ ≤ energy δ p x / δ :=
    (le_div_iff₀' h.positive).mpr ((le_add_of_nonneg_left (hp.nonneg x)).trans
      (energy_lower hp.nonneg δ x))
  have hi : Integrable (fun x => ‖fderiv ℝ p x‖) m := (h.integrable.div_const δ).mono'
    (measurable_fderiv ℝ p).norm.aestronglyMeasurable (ae_of_all _ fun x => by simpa using he x)
  refine ⟨hi,(integral_mono hi (h.integrable.div_const δ) he).trans ?_⟩
  rw [integral_div]
  exact div_le_div_of_nonneg_right h.bound h.positive.le

end EnergyBound


end
end JabinWang.JFA.Split
