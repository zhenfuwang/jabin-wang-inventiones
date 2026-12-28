import JabinWang.ShearHorizon

/-!
# Scaling the transverse heat criterion to unit viscosity and time
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Waves Concentration
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

variable {δ s t : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {g : Cell m → ℝ}

variable {κ : KernelDistribution (m+1)} {η : ℝ → ℝ} {u : Cell m → ℝ}
  {ρ : ℝ → State N m → ℝ}

variable {p : State N m → ℝ} {w : Fin N → Slab N m → E}

variable {q : ℝ → State N m → ℝ}

variable {μ : Measure (Cell m)} [IsProbabilityMeasure μ]

theorem heatMeasure_rescale (hσ : 0 < σ) (T : ℝ) :
    heatMeasure μ σ T = ENNReal.ofReal σ⁻¹ • heatMeasure μ 1 (σ*T) := by
  ext A hA
  let f := fun t => lawOfDensity (torusVolume m) (fun y => heatDensity μ 1 (t,y)) A
  let L := MeasurableEquiv.mulLeft₀ σ hσ.ne'
  have hm : Measure.map L volume = ENNReal.ofReal σ⁻¹ • volume :=
    (Real.map_volume_mul_left hσ.ne').trans (by rw [abs_of_pos (inv_pos.mpr hσ)])
  have he := lintegral_map_equiv (μ := volume) ((Ioc 0 (σ*T)).indicator f) L
  rw [hm,lintegral_smul_measure,lintegral_indicator measurableSet_Ioc] at he
  rw [heatMeasure_apply hσ T hA,Measure.smul_apply,heatMeasure_apply one_pos (σ*T) hA,he,
    ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  have hi : L t ∈ Ioc 0 (σ*T) ↔ t ∈ Ioc 0 T := by
    change σ * t ∈ Ioc 0 (σ*T) ↔ _
    simp only [mem_Ioc,mul_pos_iff_of_pos_left hσ,mul_le_mul_iff_right₀ hσ]
  by_cases ht : t ∈ Ioc 0 T
  · rw [indicator_of_mem ht,indicator_of_mem (hi.mpr ht)]
    change _ = lawOfDensity (torusVolume m) (fun y => heatDensity μ 1 (σ*t,y)) A
    simp only [heatDensity,heatTerm,one_mul]
  rw [indicator_of_notMem ht,indicator_of_notMem (mt hi.mp ht)]

theorem heatMeasure_integrable_iff (hσ : 0 < σ) (hT : 0 < T)
    (hi : Integrable g (torusVolume m)) :
    Integrable g (heatMeasure μ σ T) ↔ Integrable g (heatMeasure μ 1 1) := by
  rw [heatMeasure_rescale hσ,integrable_smul_measure
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr hσ)).ne' ENNReal.ofReal_ne_top]
  exact ⟨fun h => heatMeasure_extend one_pos (mul_pos hσ hT) hi h _,
    fun h => heatMeasure_extend one_pos one_pos hi h _⟩

/-- For integrable speeds only the behavior near time zero matters.
A single unit-scale test works for every strictly positive viscosity
on every finite positive time interval. -/
theorem admissible_iff (hσ : 0 < σ) (hT : 0 < T)
    (hn : ∀ᵐ x ∂base N m, 0 ≤ p x) (hp : (∫ x, p x ∂base N m) = 1)
    (hi : Integrable g (torusVolume m)) :
    Admissible p g σ T ↔ Admissible p g 1 1 := by
  refine forall_congr' fun i => ?_
  haveI := site_probability hn hp i
  exact heatMeasure_integrable_iff hσ hT hi

end

end Shear

end JabinWang
