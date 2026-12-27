import JabinWang.IncompressibleChaos
import Checks.ParticleExistence

/-!
# Sublinear marginals for a correlated law with a vacuum
-/

namespace JabinWang
namespace Checks.Parity
open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- The entropy maximum is exact, even though the initial density
vanishes on a set of volume 1/2 for every positive particle count. -/
theorem chaos {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) :
    let r := fun (_ : ℝ) (_ : Cell 2) => (1 : ℝ)
    ∃ ρ : ∀ N : ℕ, ℝ → (Fin N → Cell 2) → ℝ,
      (∀ N, 0 < N → (∃ w, Proposition1Solution (initial N) (ρ N) w shearBasis 0 0 lineKernel σ σ T) ∧
        intervalKL (ρ N) r T = ENNReal.ofReal (Real.log 2 / N) ∧
        ∀ k, 0 < k → intervalMarginalError k (ρ N) r T ≤
          ENNReal.ofReal (Real.sqrt (2 * k * Real.log 2) / Real.sqrt N)) ∧
      ∀ m : ℕ → ℕ, (∀ᶠ N in atTop, 0 < m N) →
        Tendsto (fun N => (m N : ℝ) / N) atTop (𝓝 0) →
          Tendsto (fun N => intervalMarginalError (m N) (ρ N) r T) atTop (𝓝 0) := by
  intro r
  have hex (N : ℕ) : ∃ p, 0 < N → ∃ w, Proposition1Solution (initial N) p
      w shearBasis 0 0 lineKernel σ σ T := by
    by_cases hn : 0 < N
    · obtain ⟨p,w,h,_⟩ := (singular hn hσ hT).2.2
      exact ⟨p,fun _ => ⟨w,h⟩⟩
    exact ⟨0,fun hn' => (hn hn').elim⟩
  choose ρ hρ using hex
  have hu (N) (hn : 0 < N) :
      intervalKL (ρ N) r T = ENNReal.ofReal (Real.log 2 / N) ∧
        ∀ k, 0 < k → intervalMarginalError k (ρ N) r T ≤
          ENNReal.ofReal (Real.sqrt (2 * k * Real.log 2) / Real.sqrt N) := by
    obtain ⟨_,h⟩ := hρ N hn
    have hb := h.incompressible hT.le hσ shearBasis_orthonormal lineKernel_mem lineKernel_solenoidal
      (zero_field shearBasis)
    dsimp only at hb
    rw [← ENNReal.ofReal_toReal (entropy hn).1, (entropy hn).2,
      ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hn)] at hb
    exact ⟨hb.1, fun k hk => (hb.2 (exchangeable N) k hk).trans_eq
      (marginalError_rate_constant k N (Real.log_nonneg (by norm_num)))⟩
  refine ⟨ρ,fun N hn => ⟨hρ N hn,hu N hn⟩,
    fun m hp hm => tendsto_of_marginal_rate (C := Real.log 2) ?_ hm⟩
  filter_upwards [eventually_gt_atTop 0, hp] with N hn hm' using (hu N hn).2 _ hm'

end Checks.Parity

end JabinWang
