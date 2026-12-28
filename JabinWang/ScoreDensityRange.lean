import JabinWang.ScoreAverageGrowth
import JabinWang.ScoreCeiling

/-!
# Two-sided density bounds from weighted score moments alone
-/

namespace JabinWang

open MeasureTheory Set Filter Finset Morrey FirstOrder
open scoped ENNReal NNReal Topology

namespace Inviscid

noncomputable section

variable {d n k : ℕ} {p v b : Cell d → ℝ} {s : Fin d → Cell d → ℝ} {M G c B ε : ℝ}

namespace ScoreSmoothing

theorem upper (hw : TorusW11 p (fun j y => p y * s j y))
    (hp : Measurable p) (h0 : ∀ᵐ y ∂torusVolume d, 0 ≤ p y)
    (hm : (∫ x, p x ∂torusVolume d) = 1)
    (hG : 0 ≤ G) (hg : ScoreGrowth (law p) s G) (k : ℕ) (x : Cell d) :
    smoothSeq volume p k x ≤ densityCeiling d G := by
  have hu := smooth_lipschitz hw k
  obtain ⟨y,hy⟩ := anchor_le hu ((smooth_mass hw k).trans hm)
  have ha : shifted p k 1 y ≤ 3 := by unfold shifted; linarith
  exact (le_add_of_nonneg_right zero_le_one).trans
    (ceiling_of_anchor (hu.add_const 1) zero_lt_one (shifted_lower hw h0 k 1)
      hG (growth hw hp h0 hG hg zero_lt_one k) ha x)

end ScoreSmoothing

/-- The weak identity ∇p = p s and linear growth of the moments under
the law of p give uniform upper and strictly positive lower bounds. No
continuity, essential boundedness or a priori positivity is assumed. -/
theorem WeightedScoreSlice.density_range (hg : WeightedScoreSlice p G)
    (hp : Measurable p) (h0 : ∀ᵐ x ∂torusVolume d, 0 ≤ p x)
    (hm : (∫ x, p x ∂torusVolume d) = 1) (hG : 0 ≤ G) :
    ∀ᵐ x ∂volume, p x ∈ Icc (densityFloor d G) (densityCeiling d G) := by
  obtain ⟨s,hw,hs⟩ := hg
  filter_upwards [smoothSeq_ae hw.locally_integrable] with x hx
  exact isClosed_Icc.mem_of_tendsto hx (Eventually.of_forall fun k =>
    ⟨ScoreSmoothing.lower hw hp h0 hm hG hs k x,ScoreSmoothing.upper hw hp h0 hm hG hs k x⟩)

end
end Inviscid
end JabinWang
