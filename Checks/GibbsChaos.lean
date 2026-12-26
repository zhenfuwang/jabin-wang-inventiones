import Checks.RepulsiveFamily
import JabinWang.Corollary1

/-!
# Strong propagation of chaos for the repulsive Gibbs laws

The double sum in the Gibbs energy is invariant under every permutation.
The k-particle errors are small simultaneously for all choices of labels.
-/

namespace JabinWang.Checks
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {d N : ℕ} {t : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem gibbs_exchangeable (W : Cell d → ℝ) (N : ℕ) :
    ExchangeableDensity (torusVolume d) (gibbsDensity (N := N) W) := by
  intro e
  filter_upwards with x
  have h (i : Fin N) := Equiv.sum_comp e (fun j => W (x i - x j))
  have he := Equiv.sum_comp e (fun i => ∑ j, W (x i - x j))
  simp only [gibbsDensity, gibbsEnergy, Function.comp_apply, h, he]

theorem repulsive_chaos (j : Fin d) (ht : 0 < t) (e : OrthonormalBasis (Fin d) ℝ E) :
    let W := repulsiveCosine j
    let κ := functionKernel (gibbsKernel W)
    let p := fun (N : ℕ) (_ : ℝ) => gibbsDensity (N := N) W
    let r := fun (_ : ℝ) (_ : Cell d) => (1 : ℝ)
    let M := FirstOrder.uniformCoefficient d 1 1 0 1 (FirstOrder.size r t)
    let C := entropyRateConstant 1 0 M (kernelNorm κ) t
    ∀ k, 0 < k →
      Tendsto (fun N => essentialMarginalError k (p N) r t) atTop (𝓝 0) ∧
      ∀ N, 0 < N → essentialMarginalError k (p N) r t ≤
        ENNReal.ofReal (Real.sqrt (2 * k * C) / Real.sqrt N) := by
  intro W κ p r M C
  have h := repulsive_pair j
  obtain ⟨hk, hd⟩ := h.membership
  have hr := uniform_reference d t
  have hF := zero_field e
  have hf := uniform_torusFlux hk hF 1 t
  have heq := (hf.interior.spaceTime ht le_rfl hr (referenceExponent_mem d) hk hd
    e.orthonormal hF).compact
  obtain ⟨_, _, hq, _, _, _, hlim⟩ := repulsive_family j ht e
  have hsol (N : ℕ) (hn : 0 < N) : EntropySolution (p N) e 0 0 κ 1 t := by
    obtain ⟨w, hw, _⟩ := hq.solution N hn
    exact ⟨w, hw⟩
  have he (N : ℕ) (_ : 0 < N) : ExchangeableOn (p N) t :=
    ae_of_all _ fun _ => gibbs_exchangeable W N
  have hrate := corollary1_rate (ρ := p) (τ := fun _ => 1) (H := 1) (S := 0)
    ht zero_lt_one zero_lt_one e hk hd hF hr heq (fun _ _ => le_rfl) hsol
    zero_le_one le_rfl (fun _ hn => repulsive_kl_le hn j) (fun _ _ => by simp)
  intro k hpos
  refine ⟨hq.marginal_tendsto hpos he hlim, fun N hn => ?_⟩
  simpa only [if_true] using (hrate N hn).2 (he N hn) k hpos

end JabinWang.Checks
