import JabinWang.ShearTerminal

/-!
# An explicit transverse heat measure computed from the initial marginals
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


/-- The initial measure is propagated for positive time by an
absolutely convergent Fourier series. No particle evolution enters
this definition. -/
def heatTerm (μ : Measure (Cell m)) (σ : ℝ) (n : Fin m → ℤ) (z : ℝ × Cell m) :=
  (heatMultiplier (σ*z.1) n : ℂ) * coeff μ n * mode (-n) z.2

def heatDensity (μ : Measure (Cell m)) (σ : ℝ) (z : ℝ × Cell m) :=
  (∑' n, heatTerm μ σ n z).re

def heatMeasure (μ : Measure (Cell m)) (σ T : ℝ) : Measure (Cell m) :=
  (lawOfDensity ((volume.restrict (Ioc 0 T)).prod (torusVolume m))
    (heatDensity μ σ)).map Prod.snd

def Admissible (p : State N m → ℝ) (g : Cell m → ℝ) (σ T : ℝ) : Prop :=
  ∀ i : Fin N, Integrable g (heatMeasure (site i p) σ T)

variable {μ : Measure (Cell m)}

theorem heatTerm_continuous (μ : Measure (Cell m)) (σ : ℝ) (n : Fin m → ℤ) :
    Continuous (heatTerm μ σ n) := by
  have hc : Continuous (fun z : ℝ × Cell m => heatMultiplier (σ*z.1) n) :=
    by unfold heatMultiplier; fun_prop
  exact ((Complex.continuous_ofReal.comp hc).mul continuous_const).mul
    ((mode_continuous _).comp continuous_snd)

variable [IsProbabilityMeasure μ]

theorem heatTerm_bound (σ : ℝ) (n : Fin m → ℤ) (z : ℝ × Cell m) :
    ‖heatTerm μ σ n z‖ ≤ heatMultiplier (σ*z.1) n := by
  rw [heatTerm,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (show 0 ≤ heatMultiplier (σ*z.1) n from (exp_pos _).le)]
  exact (mul_le_of_le_one_right (mul_nonneg (exp_pos _).le (norm_nonneg _)) (mode_bound _ _)).trans
    (mul_le_of_le_one_right (exp_pos _).le (coeff_bound _))

theorem heatTerm_summable (hσ : 0 < σ) {z : ℝ × Cell m} (ht : 0 < z.1) :
    Summable (fun n => heatTerm μ σ n z) :=
  .of_norm_bounded (multiplier_summable m (mul_pos hσ ht)) (fun n => heatTerm_bound σ n z)

theorem heatDensity_measurable (hσ : 0 < σ) (T : ℝ) :
    AEMeasurable (heatDensity μ σ) ((volume.restrict (Ioc 0 T)).prod (torusVolume m)) := by
  refine Complex.measurable_re.comp_aemeasurable (aemeasurable_of_tendsto_metrizable_ae
    (f := fun S : Finset (Fin m → ℤ) => fun z => ∑ n ∈ S, heatTerm μ σ n z) atTop
    (fun S => (continuous_finset_sum S fun n _ => heatTerm_continuous μ σ n).aemeasurable) ?_)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem measurableSet_Ioc)] with z hz
  exact (heatTerm_summable hσ hz.1).hasSum

theorem heatMeasure_apply (hσ : 0 < σ) (T : ℝ) {A : Set (Cell m)} (hA : MeasurableSet A) :
    heatMeasure μ σ T A = ∫⁻ t in Ioc 0 T,
      lawOfDensity (torusVolume m) (fun y => heatDensity μ σ (t,y)) A := by
  have hB : MeasurableSet (Prod.snd ⁻¹' A : Set (ℝ × Cell m)) := measurable_snd hA
  have hm := (heatDensity_measurable (μ := μ) hσ T).ennreal_ofReal.indicator hB
  rw [heatMeasure,Measure.map_apply measurable_snd hA,lawOfDensity,
    withDensity_apply _ hB,← lintegral_indicator hB,lintegral_prod _ hm]
  refine lintegral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [lawOfDensity,withDensity_apply _ hA,← lintegral_indicator hA]
  rfl

end

end Shear

end JabinWang
