import JabinWang.ScoreAveragePower

/-!
# Uniform score growth and positivity of the torus averages
-/

namespace JabinWang

open MeasureTheory Set Filter Finset Morrey FirstOrder
open scoped ENNReal NNReal Topology

namespace Inviscid

noncomputable section

variable {d n k : ℕ} {p v b : Cell d → ℝ} {s : Fin d → Cell d → ℝ} {M G c B ε : ℝ}

namespace ScoreSmoothing

theorem growth (hw : TorusW11 p (fun j y => p y * s j y))
    (hp : Measurable p) (h0 : ∀ᵐ y ∂torusVolume d, 0 ≤ p y)
    (hG : 0 ≤ G) (hg : ScoreGrowth (law p) s G) (he : 0 < ε) (k : ℕ) :
    ScoreGrowth (law (shifted p k ε)) (spatialScore (shifted p k ε)) G := by
  intro n hn
  have hl := shifted_lower hw h0 k ε
  have hi : MemLp (scoreSum (spatialScore (shifted p k ε))) n (law (shifted p k ε)) :=
    ((smooth_lipschitz hw k).add_const ε).score_mem he hl n
  obtain ⟨ht,hb⟩ := hg n hn
  refine ⟨hi, le_of_pow_le_pow_left₀ (show 0 < n from hn).ne' (by positivity) ?_⟩
  refine le_trans ?_ (pow_le_pow_left₀ ENNReal.toReal_nonneg hb n)
  change (eLpNorm (scoreSum (spatialScore (shifted p k ε))) n (law (shifted p k ε))).toReal ^ n ≤
    (eLpNorm (scoreSum s) n (law p)).toReal ^ n
  rw [← moment_eq_power hi (scoreSum_nonneg _) hn,
    ← moment_eq_power (show MemLp (scoreSum s) n (law p) from ht) (scoreSum_nonneg _) hn]
  exact power_integral hw hp h0 hg he hn k

theorem lower (hw : TorusW11 p (fun j y => p y * s j y))
    (hp : Measurable p) (h0 : ∀ᵐ y ∂torusVolume d, 0 ≤ p y)
    (hm : (∫ x, p x ∂torusVolume d) = 1)
    (hG : 0 ≤ G) (hg : ScoreGrowth (law p) s G) (k : ℕ) (x : Cell d) :
    densityFloor d G ≤ smoothSeq volume p k x := by
  have hu := smooth_lipschitz hw k
  obtain ⟨y,hy,ha⟩ := hu.anchor ((smooth_mass hw k).trans hm)
  apply le_of_forall_pos_le_add
  intro ε he
  exact (hu.add_const ε).floor_of_anchor he (shifted_lower hw h0 k ε) hG
    (growth hw hp h0 hG hg he k) hy (ha.trans (le_add_of_nonneg_right he.le)) x

end ScoreSmoothing

end
end Inviscid
end JabinWang
