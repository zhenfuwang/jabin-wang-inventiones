import Checks.SingularTheorem
import JabinWang.Corollary1

/-!
# Corollary 1 with unequal diffusivities and a line distribution

Use particle diffusivity σ + 1/N and the same kernel at every N.
The limiting mean-field solution has diffusivity σ. The estimate is
evaluated at the exact norm one half of the singular kernel.
-/

namespace JabinWang.Checks
open MeasureTheory Filter
open scoped ENNReal Topology

theorem lineKernel_chaos {t σ : ℝ} (ht : 0 < t) (hσ : 0 < σ) :
    let p := fun (N : ℕ) (_ : ℝ) (_ : Fin N → Cell 2) => (1 : ℝ)
    let r := fun (_ : ℝ) (_ : Cell 2) => (1 : ℝ)
    let M := FirstOrder.uniformCoefficient 2 σ 0 0 1 (FirstOrder.size r t)
    let C := entropyRateConstant 0 1 M (1 / 2) t
    Tendsto (fun N => essentialKL (p N) r t) atTop (𝓝 0) ∧
    ∀ k, 0 < k → Tendsto (fun N => essentialMarginalError k (p N) r t) atTop (𝓝 0) ∧
      ∀ N, 0 < N → essentialMarginalError k (p N) r t ≤
        ENNReal.ofReal (Real.sqrt (2 * k * C) / Real.sqrt N) := by
  intro p r M C
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let τ := fun N : ℕ => σ + 1 / (N : ℝ)
  have hτ (N) (_ : 0 < N) : σ ≤ τ N := le_add_of_nonneg_right (by positivity)
  have heq := (lineKernel_theorem1 one_pos ht hσ).2.1
  have hF := (singularShear_current 1).1
  have hr := uniform_reference 2 t
  have hsol (N) (hn : 0 < N) : EntropySolution (p N) e (shearField singularProfile)
      0 lineKernel (τ N) t :=
    ⟨0, (lineKernel_theorem1 hn ht (hσ.trans_le (hτ N hn))).2.2.1.toCompactEntropySolution⟩
  have hlim : Tendsto τ atTop (𝓝 σ) := by
    simpa [τ] using tendsto_one_div_atTop_nhds_zero_nat.const_add σ
  have h0 (N) : particleKL (torusVolume 2) (p N 0) (r 0) = 0 := by
    simp [particleKL, p, r, densityKL, productDensity]
  have hd (N) (_ : 0 < N) : |σ - τ N| ≤ 1 / N := by
    simp [τ, abs_of_nonneg]
  have he (N) (_ : 0 < N) : ExchangeableOn (p N) t :=
    ae_of_all _ fun _ _ => ae_eq_refl _
  obtain ⟨hu, hv⟩ := corollary1 (r := r) ht hσ zero_lt_one e lineKernel_mem lineKernel_solenoidal.div_mem
    hF hr heq hτ hsol hlim (by simp only [h0]; exact tendsto_const_nhds)
  have hb := corollary1_rate (r := r) ht hσ zero_lt_one e lineKernel_mem lineKernel_solenoidal.div_mem
    hF hr heq hτ hsol (H := 0) le_rfl zero_le_one (fun N _ => by simp [h0]) hd
  refine ⟨hu, fun k hk => ⟨hv he k hk, fun N hn => ?_⟩⟩
  simpa [C, M, divergenceSize, lineKernel_norm] using (hb N hn).2 (he N hn) k hk

end JabinWang.Checks
