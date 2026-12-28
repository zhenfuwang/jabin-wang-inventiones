import JabinWang.GreenPairLimit
import JabinWang.GreenSpeedPotential

/-!
# Closed formula for the cost and the Green energy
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

theorem singular_eq (hm : 1 < m) (x y : Cell m) :
    singular x y = ⨆ n, ENNReal.ofReal (pair n x y) :=
  tendsto_nhds_unique (pair_limit hm x y) (tendsto_atTop_iSup fun _ _ h =>
    ENNReal.ofReal_le_ofReal (pair_mono hm x y h))

theorem singular_symm (hm : 1 < m) (x y : Cell m) : singular x y = singular y x := by
  rw [singular_eq hm,singular_eq hm]
  exact iSup_congr fun n => congrArg ENNReal.ofReal (pair_symm n x y)

theorem singular_measurable (hm : 1 < m) (y : Cell m) :
    Measurable (fun x => singular x y) := by
  simp_rw [singular_eq hm]
  exact Measurable.iSup fun n => (pair_test n y).1.continuous.measurable.ennreal_ofReal

theorem weight_eq (hm : 1 < m) (ν : Measure (Cell m)) [IsFiniteMeasure ν] (y : Cell m) :
    weight ν y = ∫⁻ x, singular x y ∂ν := by
  simp_rw [singular_eq hm]
  rw [lintegral_iSup (f := fun n x => ENNReal.ofReal (pair n x y))
    (fun n => (pair_test n y).1.continuous.measurable.ennreal_ofReal)
    (fun _ _ h x => ENNReal.ofReal_le_ofReal (pair_mono hm x y h))]
  exact iSup_congr fun n => ofReal_integral_eq_lintegral_ofReal
    (test_integrable ν (pair_test n y)) (ae_of_all _ fun x => pair_nonneg n x y)

variable {g : Cell m → ℝ}

def exposure (g : Cell m → ℝ) (y : Cell m) :=
  ∫⁻ x, ENNReal.ofReal ‖g x‖ * singular x y ∂torusVolume m

theorem exposure_eq (hm : 1 < m) (hg : Measurable g) (hi : Integrable g (torusVolume m)) :
    exposure g = weight (lawOfDensity (torusVolume m) (fun x => ‖g x‖)) := by
  haveI := speed_finite hi
  funext y
  rw [weight_eq hm,lawOfDensity,
    lintegral_withDensity_eq_lintegral_mul _ hg.norm.ennreal_ofReal (singular_measurable hm y)]
  rfl

theorem cost_formula (hm : 1 < m) (hg : Measurable g) (hi : Integrable g (torusVolume m)) :
    ∀ᵐ y ∂torusVolume m, exposure g y < ⊤ ∧ cost g y = (exposure g y).toReal := by
  haveI := speed_finite hi
  rw [exposure_eq hm hg hi]
  exact (weight_finite hm _).mono fun _ hy => ⟨hy,rfl⟩

theorem energy_formula (hm : 1 < m) (hg : Measurable g) (hi : Integrable g (torusVolume m))
    (ν : Measure (Cell m)) :
    energy ν (lawOfDensity (torusVolume m) (fun x => ‖g x‖)) =
      ∫⁻ y, (∫⁻ x, ENNReal.ofReal ‖g x‖ * singular x y ∂torusVolume m) ∂ν := by
  change _ = ∫⁻ y, exposure g y ∂ν
  rw [exposure_eq hm hg hi]
  rfl

end Shear.Green

end

end JabinWang
