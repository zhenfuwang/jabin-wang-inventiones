import Checks.RepulsiveCosine
import Checks.GibbsTheorem
import JabinWang.EntropyFamily

/-!
# Applying the uniform estimate to a correlated family

All particle counts have the same potential and the same uniform
reference solution. The initial condition is a stationary Gibbs density,
so the error stays strictly positive at each finite N greater than one.
-/

namespace JabinWang.Checks
open MeasureTheory Set Filter
open scoped Topology ENNReal

variable {d : ℕ} {t : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem repulsive_family (j : Fin d) (ht : 0 < t) (e : OrthonormalBasis (Fin d) ℝ E) :
    let W := repulsiveCosine j
    let κ := functionKernel (gibbsKernel W)
    let p := fun (N : ℕ) (_ : ℝ) => gibbsDensity (N := N) W
    let r := fun (_ : ℝ) (_ : Cell d) => (1 : ℝ)
    let M := FirstOrder.uniformCoefficient d 1 1 0 1 (FirstOrder.size r t)
    let C := entropyRateConstant 1 0 M (kernelNorm κ) t
    ∃ v q, EntropyFamily p q r v e 0 0 κ t 1 1 (fun _ => 1) ∧
      (∀ N, 1 < N → 0 < intervalKL (q N) v t) ∧
      (∀ N, 0 < N → essentialKL (p N) r t ≤ intervalKL (q N) v t ∧
        intervalKL (q N) v t ≤ ENNReal.ofReal (C / N)) ∧
      Tendsto (fun N => intervalKL (q N) v t) atTop (𝓝 0) ∧
      Tendsto (fun N => essentialKL (p N) r t) atTop (𝓝 0) := by
  intro W κ p r M C
  have h := repulsive_pair j
  obtain ⟨hk, hd⟩ := h.membership
  have hr := uniform_reference d t
  have hF := zero_field e
  have hf := uniform_torusFlux hk hF 1 t
  have heq := (hf.interior.spaceTime ht le_rfl hr (referenceExponent_mem d) hk hd
    e.orthonormal hF).compact
  obtain ⟨v, hv⟩ := theorem1_uniform ht zero_lt_one zero_lt_one e hk hd hF hr heq
  have hsol (N : ℕ) (_ : 0 < N) : EntropySolution (p N) e 0 0 κ 1 t := by
    obtain ⟨_, hb⟩ := h.balance N
    exact ⟨_, ((hb.solution e.orthonormal ht.le).weak ht.le).compact ht zero_lt_one e hk hd
      hF.measurable⟩
  obtain ⟨q, hq⟩ := hv.family (τ := fun _ => 1) (fun _ _ => le_rfl) hsol
  have h0 (N : ℕ) (hn : 0 < N) : particleKL (torusVolume d) (p N 0) (r 0) ≤
      ENNReal.ofReal (1 / N) := repulsive_kl_le hn j
  have hlim : Tendsto (fun N => particleKL (torusVolume d) (p N 0) (r 0)) atTop (𝓝 0) := by
    have hh := ENNReal.tendsto_ofReal tendsto_one_div_atTop_nhds_zero_nat
    rw [ENNReal.ofReal_zero] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (Eventually.of_forall fun _ => zero_le _) ((eventually_gt_atTop 0).mono h0)
  refine ⟨v, q, hq, ?_, hq.rate ht.le zero_lt_one zero_le_one h0
    (S := 0) (D := 0) (fun _ _ => by simp) (fun _ _ => by simp [divergenceCost]),
    hq.tendsto zero_lt_one tendsto_const_nhds hlim⟩
  intro N hn
  have hn' := zero_lt_one.trans hn
  have he := particleKL_congr (hq.particle N hn').initial
    (show r 0 =ᵐ[torusVolume d] v 0 from ae_restrict_of_ae hv.initial.symm)
  exact (repulsive_kl_pos hn j).trans_le (he.le.trans (particleKL_le_intervalKL
    (left_mem_Icc.mpr ht.le)))

end JabinWang.Checks
