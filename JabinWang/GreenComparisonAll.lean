import JabinWang.GreenLineDensity

/-!
# Comparing occupation measures in every transverse dimension
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Shear
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear.Green

variable {m : ℕ} {a b r s t δ A B C D ε σ T : ℝ} {u v : Cell m → ℝ}

variable {ν μ τ : Measure (Cell m)} {c : Cell m}

theorem comparison_all {σ' B' T' : ℝ} (m : ℕ)
    (hσ : 0 < σ) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hσ' : 0 < σ') (hB' : 0 ≤ B') (hT' : 0 ≤ T') :
    ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∀ (ν μ τ : Measure (Cell m))
      [IsProbabilityMeasure ν] [IsFiniteMeasure μ] [IsFiniteMeasure τ],
      μ ≪ torusVolume m → τ ≪ torusVolume m →
      Transport ν μ σ B T → Transport ν τ σ' B' T' → μ ≤ cover τ A D := by
  rcases le_or_gt m 1 with hm|hm
  · obtain ⟨A,hA,he⟩ := small_density hm hσ hB hT
    refine ⟨A,1,hA,one_pos,?_⟩
    intro ν μ τ _ _ _ ha _ h _
    unfold cover
    exact (he ν μ ha h).trans (le_add_of_nonneg_right bot_le)
  exact comparison hm hσ hB hT hσ' hB' hT'

theorem Transport.transfer {σ' B' T' : ℝ} {g : Cell m → ℝ}
    [IsProbabilityMeasure ν] [IsFiniteMeasure μ] [IsFiniteMeasure τ]
    (h : Transport ν μ σ B T) (h' : Transport ν τ σ' B' T')
    (hσ : 0 < σ) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hσ' : 0 < σ') (hB' : 0 ≤ B') (hT' : 0 ≤ T')
    (ha : μ ≪ torusVolume m) (hb : τ ≪ torusVolume m)
    (hg : Integrable g (torusVolume m)) (hi : Integrable g τ) : Integrable g μ := by
  obtain ⟨A,D,_,_,he⟩ := comparison_all m hσ hB hT hσ' hB' hT'
  exact (cover_integrable hg hi A D).mono_measure (he ν μ τ ha hb h h')

end Shear.Green

end

end JabinWang
