import JabinWang.DivergenceInterval

/-!
# Vanishing divergence production and full particle convergence
-/

namespace JabinWang
namespace DivergenceEstimate

open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace

noncomputable section

variable {d : ℕ} {T : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : ℕ → Cell d → E} {κ : ℕ → KernelDistribution d}
  {ρ : ∀ N, ℝ → (Fin N → Cell d) → ℝ} {w : ∀ N, Fin N → ℝ × (Fin N → Cell d) → E}
  {τ : ℕ → ℝ} {p : ∀ N, (Fin N → Cell d) → ℝ}
  {q : ∀ N, ℝ → (Fin N → Cell d) → ℝ} {f : ℕ → Cell d → ℝ}

local notation "m" => fun N : ℕ => Measure.pi (fun _ : Fin N => torusVolume d)

/-- Vanishing total entropy persists when the ratio of the squared
divergence norm to the particle diffusivity tends to zero. The kernels
can vary freely under this condition. -/
theorem limit (hT : 0 ≤ T) (he : Orthonormal ℝ e)
    (hτ : ∀ N, 0 < N → 0 < τ N)
    (hk : ∀ N, 0 < N → NegSobolev (κ N))
    (hd : ∀ N, 0 < N → NegSobolev (kernelDiv (κ N)))
    (hF : ∀ N, 0 < N → BoundedDivergence (F N) (f N) e)
    (h : ∀ N, 0 < N → ClosedEntropySolution (ρ N) (w N) e (F N) (f N) (κ N) (τ N) T)
    (hi : Tendsto (fun N => absoluteKL (m N) (ρ N 0)) atTop (𝓝 0))
    (hg : Tendsto (fun N => growth (κ N) (τ N)) atTop (𝓝 0))
    (hc : Tendsto (fun N : ℕ => (N:ℝ) * divergenceSize (f N)) atTop (𝓝 0)) :
    JointEntropyConvergence ρ w τ T := by
  have h₀ : Tendsto (fun N => (absoluteKL (m N) (ρ N 0)).toReal) atTop (𝓝 0) := by
    simpa using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hi
  let R := fun N => ENNReal.ofReal (upper (absoluteKL (m N) (ρ N 0)).toReal
    (growth (κ N) (τ N)) (N * divergenceSize (f N)) T)
  have hR : Tendsto R atTop (𝓝 0) := upper_zero T h₀ hg hc
  have hb : ∀ᶠ N in atTop, intervalAbsoluteKL (ρ N) T ≤ R N ∧
      ENNReal.ofReal (τ N) * totalFisher (ρ N) (w N) T ≤ 2 * R N := by
    filter_upwards [eventually_gt_atTop 0, hi.eventually (gt_mem_nhds ENNReal.zero_lt_top)]
      with N hN hn
    exact interval hN hT (hτ N hN) he (hk N hN) (hd N hN) (hF N hN) (h N hN) hn.ne
  have ht : Tendsto (fun N => intervalAbsoluteKL (ρ N) T) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hR
      (Eventually.of_forall fun _ => zero_le _) (hb.mono fun _ h => h.1)
  have hj : Tendsto (fun N => intervalJointError (ρ N) T) atTop (𝓝 0) := by
    apply tendsto_pinsker_zero ht
    filter_upwards [eventually_gt_atTop 0] with N hN using (h N hN).joint_bound hN
  refine ⟨ht, ?_, hj, ?_⟩
  · have hl := ENNReal.Tendsto.const_mul (a := 2) hR (Or.inr (by norm_num))
    rw [mul_zero] at hl
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
      (Eventually.of_forall fun _ => zero_le _) (hb.mono fun _ h => h.2)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hj
      (Eventually.of_forall fun _ => zero_le _) ?_
    filter_upwards [eventually_gt_atTop 0] with N hN using iSup_le (h N hN).all_marginals

end

end DivergenceEstimate

end JabinWang
