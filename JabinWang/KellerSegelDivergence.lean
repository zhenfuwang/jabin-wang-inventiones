import JabinWang.KellerSegel
import JabinWang.DiracObstruction

/-!
# Failure of the divergence condition for radial poles with bounded remainders
-/

namespace JabinWang
namespace KellerSegel

open MeasureTheory Set Filter Vortex SquareGreen
open scoped Real Topology

noncomputable section

variable {R S : Fin 2 → Cell 2 → ℝ} {B C α : ℝ}

open Concentration

/-- The radial pole has nonzero flux through arbitrarily small circles.
No bounded perturbation, even a discontinuous one, can cancel that flux. -/
theorem Remainder.div_limit (h : Remainder R B) (α : ℝ) :
    Tendsto (fun r => kernelDiv (functionKernel (field α R)) () (test 2 r))
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * π * α)) := by
  obtain ⟨_, k⟩ := regular_bound α
  have ht := (h.sub k).div_mem.concentration_limit (by decide) ()
  have hv := density_limit (d := 2) (by decide)
    (f := fun _ => (1 : ℝ)) (integrable_const _)
  simp only [one_mul] at hv
  have hl := ((hv.const_sub 1).const_mul (2 * π * α)).add ht
  rw [sub_zero, mul_one, add_zero] at hl
  refine hl.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
  simp only [h.div_eq α (Concentration.periodic 2 hr.1), test_at_zero 2 hr.1 hr.2]

/-- The second negative Sobolev assumption in Theorem 1 fails as soon
as the coefficient of the pole is nonzero. -/
theorem Remainder.div_mem_iff (h : Remainder R B) :
    NegSobolev (kernelDiv (functionKernel (field α R))) ↔ α = 0 := by
  constructor
  · intro hk
    have he := tendsto_nhds_unique (h.div_limit α) (hk.concentration_limit (by decide) ())
    exact (mul_eq_zero.mp he).resolve_left (by positivity)
  intro he
  subst α
  have hz : field 0 R = R := by ext; simp [field]
  rw [hz]
  exact h.div_mem

/-- There is no integrable function giving this divergence. The statement
does not assume an integrable density for any derivative of the correction. -/
theorem Remainder.div_not_integrable (h : Remainder R B) (hα : α ≠ 0)
    {f : Cell 2 → ℝ} (hf : Integrable f (torusVolume 2))
    (he : ∀ φ, PeriodicTest φ →
      kernelDiv (functionKernel (field α R)) () φ = ∫ x, f x * φ x ∂torusVolume 2) :
    False := by
  have hl := density_limit (by decide) hf
  have hz : 2 * π * α = 0 := by
    refine tendsto_nhds_unique ((h.div_limit α).congr' ?_) hl
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
    exact he _ (Concentration.periodic 2 hr.1)
  exact hα ((mul_eq_zero.mp hz).resolve_left (by positivity))

theorem Remainder.no_integrableKernel (h : Remainder R B) (hα : α ≠ 0) (f : Cell 2 → ℝ) :
    ¬ IntegrableKernel (field α R) f := fun hk =>
  h.div_not_integrable hα hk.divergence.integrable hk.divergence.action

/-- The two conditions are separated by the clockwise rotation of (3). -/
theorem obstruction (hα : α ≠ 0) :
    NegSobolev (functionKernel (canonical α)) ∧
      ¬ NegSobolev (kernelDiv (functionKernel (canonical α))) ∧
      ∀ f, ¬ IntegrableKernel (canonical α) f := by
  obtain ⟨_, h⟩ := regular_bound α
  exact ⟨canonical_mem α, fun hk => hα (h.div_mem_iff.mp hk), h.no_integrableKernel hα⟩

end

end KellerSegel

end JabinWang
