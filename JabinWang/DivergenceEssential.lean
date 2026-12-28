import JabinWang.DivergenceDefinition
import JabinWang.JointEntropyTraces

/-!
# Full particle limits independent of the representative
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

/-- Essential time bounds on the input densities. All orders are taken
simultaneously, with no restriction on their growth. -/
theorem essential (hT : 0 < T) (e : OrthonormalBasis (Fin d) ℝ E)
    (hτ : ∀ N, 0 < N → 0 < τ N)
    (hk : ∀ N, 0 < N → NegSobolev (κ N))
    (hd : ∀ N, 0 < N → NegSobolev (kernelDiv (κ N)))
    (hF : ∀ N, 0 < N → BoundedDivergence (F N) (f N) e)
    (h : ∀ N, 0 < N → CompactEntropySolution (ρ N) (w N) e (F N) (f N) (κ N) (τ N) T)
    (hi : Tendsto (fun N => absoluteKL (m N) (ρ N 0)) atTop (𝓝 0))
    (hg : Tendsto (fun N => growth (κ N) (τ N)) atTop (𝓝 0))
    (hc : Tendsto (fun N : ℕ => (N:ℝ) * divergenceSize (f N)) atTop (𝓝 0)) :
    Tendsto (fun N => essentialAbsoluteKL (ρ N) T) atTop (𝓝 0) ∧
    Tendsto (fun N => ENNReal.ofReal (τ N) * totalFisher (ρ N) (w N) T) atTop (𝓝 0) ∧
    Tendsto (fun N => essentialJointError (ρ N) T) atTop (𝓝 0) ∧
    Tendsto (fun N => ⨆ j : ℕ, essentialMarginalError j (ρ N) (fun _ _ => 1) T) atTop (𝓝 0) := by
  obtain ⟨q, hq, hs⟩ := compact hT e hτ hk hd hF h hi hg hc
  have ht : ∀ᶠ N in atTop, ∃ B, ClosedTraces (ρ N) (q N) (fun _ _ => 1) T (fun _ => B) := by
    filter_upwards [eventually_gt_atTop 0, hi.eventually (gt_mem_nhds ENNReal.zero_lt_top)]
      with N hN hn using (hs N hN).2.2 hn.ne
  have hu : ∀ᶠ N in atTop, intervalAbsoluteKL (q N) T = essentialAbsoluteKL (ρ N) T ∧
      intervalJointError (q N) T = essentialJointError (ρ N) T := by
    filter_upwards [eventually_gt_atTop 0, ht] with N hN hn
    obtain ⟨B,hB⟩ := hn
    exact hB.joint_suprema hN (h N hN).toProbabilityData
  refine ⟨hq.entropy.congr' (hu.mono fun _ hu => hu.1), hq.dissipation.congr' ?_,
    hq.joint.congr' (hu.mono fun _ hu => hu.2), hq.marginals.congr' ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with N hN
    rw [(hs N hN).1.totalFisher le_rfl]
  · filter_upwards [eventually_gt_atTop 0, ht] with N hN hn
    obtain ⟨B,hB⟩ := hn
    have hv : ReferenceVersion (fun _ _ => 1) (fun _ (_ : Cell d) => 1) T 1 :=
      ⟨uniformTraceReference d T, ae_eq_refl _, ae_of_all _ fun _ => ae_eq_refl _⟩
    exact iSup_congr (hB.intervalMarginalError_eq (h N hN).toProbabilityData hv)

end

end DivergenceEstimate

end JabinWang
