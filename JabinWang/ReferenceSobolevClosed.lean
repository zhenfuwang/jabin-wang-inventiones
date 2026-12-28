import JabinWang.ReferenceTestVersion
import JabinWang.Theorem1Compact

/-!
# Closed-interval spatial bounds from the reference equation alone
-/

namespace JabinWang

open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

open SobolevTrace

variable {d : ℕ} {p : ℝ≥0∞} {M L T c s : ℝ} {v r : ℝ → Cell d → ℝ}
  {u w : Cell d → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {κ : KernelDistribution d} {F : Cell d → E} {σ : ℝ}

variable {f : Cell d → ℝ}

/-- A continuous reference version satisfying all the Sobolev bounds
simultaneously, without using a particle solution. The last clause keeps
every original bound and also applies to a separately given L∞ bound. -/
structure ClosedSobolevReference (r v : ℝ → Cell d → ℝ) (T c : ℝ) : Prop
    extends ReferenceVersion r v T c where
  all : ∀ q : ℝ, 1 ≤ q → ∃ M, 0 ≤ M ∧ ∀ s ∈ Icc 0 T, Bounds v s (ENNReal.ofReal q) M
  preserve : ∀ (p : ℝ≥0∞) (M : ℝ), 1 ≤ p → 0 ≤ M →
    (∀ᵐ u ∂volume.restrict (Icc 0 T), TorusSobolevAt (r u) p M) →
      TorusSobolevAt (r 0) p M ∧ ∀ s ∈ Icc 0 T, Bounds v s p M

theorem ReferenceVersion.sobolev_closed (hv : ReferenceVersion r v T c)
    (hT : 0 < T) (hr : TorusReference r T c) : ClosedSobolevReference r v T c :=
  ⟨hv, hv.sobolev_times hT hr, fun _ _ hp hM ha =>
    ⟨hv.initial_sobolev hT hr hp hM ha, fun _ hs => hv.bounds_at hT hr hp hM ha hs⟩⟩

/-- The only PDE input is the compact-test flux equation. The extension to
tests reaching the terminal time and the Sobolev closure use the same v. -/
theorem reference_sobolev_closed (hT : 0 < T) (hc : 0 < c)
    (he : Orthonormal ℝ e) (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (hr : TorusReference r T c)
    (heq : CompactFluxEquation κ F r e σ T) :
    ∃ v, ClosedSobolevReference r v T c ∧ SpaceTimeFluxEquation κ F v e σ T := by
  have hdata := (hr.data (referenceExponent_mem d)).1
  have hf := (compactFlux_iff_spaceTime hT hdata hk hd he hF).mp heq
  obtain ⟨_, v, _, _, h, _⟩ := (hf.toProducts hT.le hdata).representative hT hdata (kernelSplit_chosen hk hd) he hF
  have hv : ReferenceVersion r v T c := ⟨h.traceReference hc, h.initial, h.agree⟩
  exact ⟨v, hv.sobolev_closed hT hr, hv.spaceTime hT.le hf⟩

end JabinWang
