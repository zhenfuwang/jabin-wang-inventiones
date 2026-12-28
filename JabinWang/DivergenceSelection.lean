import JabinWang.ParticleSelection

/-!
# Closed particle laws for a triangular array of entropy solutions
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

/-- Keep each weak gradient and the original initial law. Finitely
many infinite entropies do not obstruct the selection. -/
theorem select (hT : 0 < T) (e : OrthonormalBasis (Fin d) ℝ E)
    (hτ : ∀ N, 0 < N → 0 < τ N)
    (hk : ∀ N, 0 < N → NegSobolev (κ N))
    (hd : ∀ N, 0 < N → NegSobolev (kernelDiv (κ N)))
    (hF : ∀ N, 0 < N → BoundedDivergence (F N) (f N) e)
    (h : ∀ N, 0 < N → CompactEntropySolution (ρ N) (w N) e (F N) (f N) (κ N) (τ N) T) :
    ∃ q : ∀ N, ℝ → (Fin N → Cell d) → ℝ, ∀ N, 0 < N → ParticleVersion (ρ N) (q N) T ∧
      ClosedEntropySolution (q N) (w N) e (F N) (f N) (κ N) (τ N) T ∧
      (absoluteKL (m N) (ρ N 0) ≠ ∞ →
        ∃ B, ClosedTraces (ρ N) (q N) (fun _ _ => 1) T (fun _ => B)) := by
  have one (N) (hn : 0 < N) : ∃ a, ParticleVersion (ρ N) a T ∧
      ClosedEntropySolution a (w N) e (F N) (f N) (κ N) (τ N) T ∧
      (absoluteKL (m N) (ρ N 0) ≠ ∞ → ∃ B, ClosedTraces (ρ N) a (fun _ _ => 1) T
        (fun _ => B)) := by
    by_cases hi : absoluteKL (m N) (ρ N 0) ≠ ∞
    · obtain ⟨q, hv, hc, ht⟩ := (h N hn).selection hn hT (hτ N hn) e (hk N hn)
        (hd N hn) (hF N hn) hi
      exact ⟨q, hv, hc, fun _ => ht⟩
    obtain ⟨a, hv, hp, hm⟩ := (h N hn).toProbabilityData.version
    refine ⟨a, hv, (h N hn).closed hT (hτ N hn) e (hk N hn) (hd N hn) (hF N hn)
      hv hp (fun s _ => hm s) (fun hs => (hi hs).elim), fun hs => (hi hs).elim⟩
  choose! q hq using one
  exact ⟨q, hq⟩

end

end DivergenceEstimate

end JabinWang
