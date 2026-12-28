import JabinWang.GreenComparison
import JabinWang.ExistenceFieldCut

/-!
# Transport invariance of integrability and uniform truncation tails
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Shear
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear.Green

variable {m : ℕ} {a b r s t δ A B C D ε σ T : ℝ} {u v : Cell m → ℝ}

variable {ν μ τ : Measure (Cell m)} {c : Cell m}

open Existence

variable {σ' B' T' : ℝ} {g : Cell m → ℝ}
  [IsProbabilityMeasure ν] [IsFiniteMeasure μ] [IsFiniteMeasure τ]

theorem Transport.integrable (hm : 1 < m)
    (hσ : 0 < σ) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hσ' : 0 < σ') (hB' : 0 ≤ B') (hT' : 0 ≤ T')
    (ha : μ ≪ torusVolume m) (hb : τ ≪ torusVolume m)
    (h : Transport ν μ σ B T) (h' : Transport ν τ σ' B' T')
    (hg : Integrable g (torusVolume m)) (hi : Integrable g τ) : Integrable g μ := by
  obtain ⟨A,D,_,_,he⟩ := comparison hm hσ hB hT hσ' hB' hT'
  exact (cover_integrable hg hi A D).mono_measure (he ν μ τ ha hb h h')

/-- The integrability class depends on the starting law. In particular
the drift, positive viscosity and time horizon may all change. -/
theorem Transport.integrable_iff (hm : 1 < m)
    (hσ : 0 < σ) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hσ' : 0 < σ') (hB' : 0 ≤ B') (hT' : 0 ≤ T')
    (ha : μ ≪ torusVolume m) (hb : τ ≪ torusVolume m)
    (h : Transport ν μ σ B T) (h' : Transport ν τ σ' B' T')
    (hg : Integrable g (torusVolume m)) : Integrable g μ ↔ Integrable g τ :=
  ⟨h'.integrable hm hσ' hB' hT' hσ hB hT hb ha h hg,
    h.integrable hm hσ hB hT hσ' hB' hT' ha hb h' hg⟩

/-- The choice of truncation level is uniform over the entire family
of transported occupation measures. -/
theorem uniform_tail (hm : 1 < m)
    (hσ : 0 < σ) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hσ' : 0 < σ') (hB' : 0 ≤ B') (hT' : 0 ≤ T')
    (hb : τ ≪ torusVolume m) (h' : Transport ν τ σ' B' T')
    (hg : Measurable g) (hi : Integrable g (torusVolume m)) (hj : Integrable g τ)
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (μ : Measure (Cell m)) [IsFiniteMeasure μ],
      μ ≪ torusVolume m → Transport ν μ σ B T →
      (∫ y, ‖g y - truncate g n y‖ ∂μ) < ε := by
  obtain ⟨A,D,_,_,he⟩ := comparison hm hσ hB hT hσ' hB' hT'
  have hcov := cover_integrable hi hj A D
  filter_upwards [(truncate_tail hg hcov).eventually (gt_mem_nhds hε)] with n hn
  intro μ _ ha h
  exact lt_of_le_of_lt (integral_mono_measure (he ν μ τ ha hb h h')
    (ae_of_all _ fun _ => norm_nonneg _) (hcov.sub (truncate_integrable hg hcov n)).norm) hn

end Shear.Green

end

end JabinWang
