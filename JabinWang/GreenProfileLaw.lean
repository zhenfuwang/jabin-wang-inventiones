import JabinWang.GreenEnergyIntegral

/-!
# Limiting potential and its associated measure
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

def weightedVolume (ν : Measure (Cell m)) :=
  lawOfDensity (torusVolume m) (profileOf ν)

theorem weighted_ac (ν : Measure (Cell m)) : weightedVolume ν ≪ torusVolume m :=
  withDensity_absolutelyContinuous _ _

theorem weighted_finite (hm : 1 < m) (ν : Measure (Cell m)) [IsFiniteMeasure ν] :
    IsFiniteMeasure (weightedVolume ν) :=
  ⟨by rw [weightedVolume,lawOfDensity_mass (profile_integrable hm ν)
    (ae_of_all _ (profile_nonneg _))]; exact ENNReal.ofReal_lt_top⟩

theorem mean_tendsto (hm : 1 < m) (ν : Measure (Cell m)) [IsFiniteMeasure ν] :
    ∀ᵐ y ∂torusVolume m, Tendsto (fun n => mean ν n y) atTop (𝓝 (profileOf ν y)) := by
  filter_upwards [weight_finite hm ν] with y hy
  have ht : Tendsto (fun n => ENNReal.ofReal (mean ν n y)) atTop (𝓝 (weight ν y)) :=
    tendsto_atTop_iSup fun _ _ h => ENNReal.ofReal_le_ofReal (mean_mono hm ν y h)
  simpa only [Function.comp_def,ENNReal.toReal_ofReal (mean_nonneg _ _ _)] using
    (ENNReal.tendsto_toReal hy.ne).comp ht

theorem weighted_limit (hm : 1 < m) (hu : PeriodicTest u) (hn : ∀ y, 0 ≤ u y)
    (ν : Measure (Cell m)) [IsFiniteMeasure ν] :
    Tendsto (fun n => ∫ y, mean ν n y * u y ∂torusVolume m) atTop
      (𝓝 (∫ y, u y ∂weightedVolume ν)) := by
  rw [weightedVolume,density_integral (profile_measurable _) (ae_of_all _ (profile_nonneg _))]
  exact integral_tendsto_of_tendsto_of_monotone
    (fun n => hu.integrable_mul_right (mean_integrable _ ν n))
    (hu.integrable_mul_right (profile_integrable hm ν))
    (ae_of_all _ fun y _ _ he => mul_le_mul_of_nonneg_right (mean_mono hm ν y he) (hn y))
    ((mean_tendsto hm ν).mono fun y hy => hy.mul_const _)

theorem start_integrable (ν : Measure (Cell m)) [IsFiniteMeasure ν] (n : ℕ) :
    Integrable (start ν (scale n)) (torusVolume m) := by
  have ht := potential_test m (scale_mem n).1 (poleOrder m)
  obtain ⟨B,hB⟩ := ht.bounded
  have hi : Integrable (fun z : Cell m × Cell m =>
      potential (scale n) (poleOrder m) (z.1+z.2)) (ν.prod (torusVolume m)) :=
    Integrable.of_bound (ht.1.continuous.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable
      B (ae_of_all _ fun _ => hB _)
  exact hi.integral_prod_right

theorem start_periodic (ν : Measure (Cell m)) (n : ℕ) (hu : PeriodicTest u)
    (z : Fin m → ℤ) : Function.Periodic (fun c => start ν (scale n) c * u (-offset m - c))
      (fun j => (z j : ℝ)) := by
  intro c
  have hf := (hu.reflect (-offset m)).2 z c
  have he := (potential_test m (scale_mem n).1 (poleOrder m)).2 z
  simp only [start,← add_assoc,he _,hf]

theorem start_dual (ν : Measure (Cell m)) (n : ℕ) (hu : PeriodicTest u) :
    (∫ c, start ν (scale n) c * u (-offset m - c) ∂torusVolume m) =
      ∫ y, mean ν n y * u y ∂torusVolume m := by
  rw [← integral_cell_sub (start_periodic ν n hu) (-offset m)]
  simp only [sub_sub_cancel,mean_start]

end Shear.Green

end

end JabinWang
