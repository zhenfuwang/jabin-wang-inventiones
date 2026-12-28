import JabinWang.Lemma2

/-!
# Time integrability of relative entropy directly from Lemma 2
-/

namespace JabinWang

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {u w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {I D H : ℝ → ℝ} {s T σ τ β M B C c : ℝ}

open Inviscid RoughReference FirstOrder
variable {R A G J K : ℝ}

theorem particleEntropy_measurable (hρ : Measurable (Function.uncurry ρ))
    (hr : Measurable (Function.uncurry r)) :
    Measurable (fun t => particleEntropy (torusVolume d) (ρ t) (r t)) := by
  have hp : Measurable (fun z : ℝ × (Fin N → Cell d) => productDensity N (r z.1) z.2) :=
    Finset.measurable_prod (f := fun i (z : ℝ × (Fin N → Cell d)) => r z.1 (z.2 i)) Finset.univ fun i _ =>
      hr.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  unfold particleEntropy normalizedRelativeEntropy
  exact (hρ.mul (hρ.div hp).log).stronglyMeasurable.integral_prod_right'.measurable.div_const _

/-- A continuous majorant removes the apparent singularity of C₁ at
the initial time. No time integrability of the entropy is postulated. -/
theorem Lemma2Bound.interval (h : Lemma2Bound ρ q w e r v κ f I σ τ β T M)
    (ht : 0 ≤ T) (hβ : 0 < β)
    (hq : ParticleVersion ρ q T) (hv : ReferenceVersion r v T c)
    (hr : Measurable (Function.uncurry r))
    (hd : EntropyDefect (entropyDefect q w f κ τ) T)
    (hi : IntervalIntegrable I volume 0 T)
    (hn : ∀ᵐ s ∂volume.restrict (Icc 0 T), 0 ≤ particleEntropy (torusVolume d) (ρ s) (r s)) :
    IntervalIntegrable (fun t => particleEntropy (torusVolume d) (ρ t) (r t)) volume 0 T := by
  let Z := fun t => (fisherBudget N (initialBoltzmann ρ) κ f β t + 2 * t * M ^ 2) * |σ-τ|
  have hz : Continuous Z := by unfold Z fisherBudget; fun_prop
  have hp := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  rw [uIcc_of_le ht] at hp
  have hJ := ((continuousOn_const
    (c := particleEntropy (torusVolume d) (ρ 0) (r 0))).add hp).add hz.continuousOn
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
  refine (hJ.integrableOn_Icc).mono' (particleEntropy_measurable hq.measurable hr).aestronglyMeasurable ?_
  have hs : ∀ᵐ t ∂volume.restrict (Icc 0 T), t ∈ Ioc (0 : ℝ) T := by
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioc
  filter_upwards [hs,hn,h.original hq hv hd] with t ht' hn' hest
  rw [lemma2Coefficient_mul ht'.1] at hest
  rw [Real.norm_of_nonneg hn']
  exact hest.trans (add_le_add_right (sub_le_self _
    (mul_nonneg hβ.le (fisherIntegral_nonneg _ _ _ _ _))) _)
end JabinWang
