import JabinWang.DivergenceLimit
import JabinWang.DivergenceSelection

/-!
# Convergence from Definition 2 with the original weak gradients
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

/-- Start with the almost-everywhere entropy inequalities in Definition 2.
The gradients used for these inequalities also work at every endpoint
on a single family of representatives. -/
theorem compact (hT : 0 < T) (e : OrthonormalBasis (Fin d) ℝ E)
    (hτ : ∀ N, 0 < N → 0 < τ N)
    (hk : ∀ N, 0 < N → NegSobolev (κ N))
    (hd : ∀ N, 0 < N → NegSobolev (kernelDiv (κ N)))
    (hF : ∀ N, 0 < N → BoundedDivergence (F N) (f N) e)
    (h : ∀ N, 0 < N → CompactEntropySolution (ρ N) (w N) e (F N) (f N) (κ N) (τ N) T)
    (hi : Tendsto (fun N => absoluteKL (m N) (ρ N 0)) atTop (𝓝 0))
    (hg : Tendsto (fun N => growth (κ N) (τ N)) atTop (𝓝 0))
    (hc : Tendsto (fun N : ℕ => (N:ℝ) * divergenceSize (f N)) atTop (𝓝 0)) :
    ∃ q : ∀ N, ℝ → (Fin N → Cell d) → ℝ, JointEntropyConvergence q w τ T ∧
      ∀ N, 0 < N → ParticleVersion (ρ N) (q N) T ∧
        ClosedEntropySolution (q N) (w N) e (F N) (f N) (κ N) (τ N) T ∧
        (absoluteKL (m N) (ρ N 0) ≠ ∞ →
          ∃ B, ClosedTraces (ρ N) (q N) (fun _ _ => 1) T (fun _ => B)) := by
  obtain ⟨q, hq⟩ := select hT e hτ hk hd hF h
  refine ⟨q, limit hT.le e.orthonormal hτ hk hd hF (fun N hn => (hq N hn).2.1) ?_ hg hc, hq⟩
  refine hi.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hn
  exact densityKL_congr (hq N hn).1.initial (ae_eq_refl _)

end

end DivergenceEstimate

end JabinWang
