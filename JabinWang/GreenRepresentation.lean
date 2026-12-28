import JabinWang.GreenTwoSided

/-!
# Occupation compared with the Green potential of the initial law
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Shear
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear.Green

variable {m : ℕ} {a b r s t δ A B C D ε σ T : ℝ} {u v : Cell m → ℝ}

variable {ν μ τ : Measure (Cell m)} {c : Cell m}

open Metric Concentration

variable {n k : ℕ}

/-- The comparison is uniform over both the starting law and the
transport. It only involves the dimension, diffusivity, transverse
bound and horizon. -/
theorem representation (hm : 1 < m) (hσ : 0 < σ) (hB : 0 ≤ B) (hT : 0 ≤ T) :
    ∃ A C D : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ 0 ≤ D ∧
      ∀ (ν μ : Measure (Cell m)) [IsProbabilityMeasure ν] [IsFiniteMeasure μ],
        μ ≪ torusVolume m → Transport ν μ σ B T →
        μ ≤ cover (weightedVolume ν) A C ∧ weightedVolume ν ≤ cover μ A D := by
  obtain ⟨A,C,D,hA,hC,hD,h⟩ := source_comparison hm hσ hB hT
  refine ⟨A,C,D,hA,hC,hD,?_⟩
  intro ν μ _ _ ha ht
  haveI := weighted_finite hm ν
  constructor
  · refine le_cover_of_test ha (weighted_ac _) hA hC fun u hu hn => ?_
    exact le_of_tendsto_of_tendsto' (blur_integral hm hu μ)
      (tendsto_const_nhds.add ((weighted_limit hm hu hn ν).const_mul C))
      (fun n => probe_to_mean hu hn n fun c => (h ν μ ht n c).1)
  refine le_cover_of_test (weighted_ac _) ha hA hD fun u hu hn => ?_
  exact le_of_tendsto_of_tendsto' (weighted_limit hm hu hn ν)
    (tendsto_const_nhds.add ((blur_integral hm hu μ).const_mul D))
    (fun n => mean_to_probe hu hn n fun c => (h ν μ ht n c).2)

variable [IsProbabilityMeasure ν] [IsFiniteMeasure μ] {g : Cell m → ℝ}

theorem Transport.weighted_iff (h : Transport ν μ σ B T)
    (hm : 1 < m) (hσ : 0 < σ) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (ha : μ ≪ torusVolume m) (hg : Integrable g (torusVolume m)) :
    Integrable g μ ↔ Integrable g (weightedVolume ν) := by
  obtain ⟨A,C,D,_,_,_,he⟩ := representation hm hσ hB hT
  obtain ⟨h₁,h₂⟩ := he _ _ ha h
  exact ⟨fun hi => (cover_integrable hg hi A D).mono_measure h₂,
    fun hi => (cover_integrable hg hi A C).mono_measure h₁⟩

end Shear.Green

end

end JabinWang
