import JabinWang.ShearVisitBall
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-!
# Domination of the occupation measure in transverse dimension two
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Waves Concentration
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

variable {δ s t : ℝ}

variable {c : Cell m}

open Metric

theorem domination {μ : Measure (Cell m)} [IsFiniteMeasure μ]
    (ha : μ ≪ torusVolume m) {C : ℝ}
    (hb : ∀ x : Cell m, ∀ r ∈ Ioc (0:ℝ) 1, μ.real (closedBall x r) ≤ C * (2 * r)^m) :
    μ ≤ ENNReal.ofReal C • torusVolume m := by
  have hc : 0 ≤ C := by
    have hn := measureReal_nonneg.trans (hb 0 1 ⟨zero_lt_one, le_rfl⟩)
    exact nonneg_of_mul_nonneg_left hn (by positivity)
  have hv : μ ≪ volume := ha.trans Measure.restrict_le_self.absolutelyContinuous
  have hu : μ.rnDeriv volume ≤ᵐ[volume] fun _ => ENNReal.ofReal C := by
    filter_upwards [Besicovitch.ae_tendsto_rnDeriv μ volume] with x hx
    refine le_of_tendsto hx ?_
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
    rw [Real.volume_pi_closedBall _ hr.1.le, Fintype.card_fin]
    have hr' := hr.1
    rw [ENNReal.div_le_iff (by positivity) ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_mul hc]
    exact (ENNReal.ofReal_toReal (measure_ne_top μ (closedBall x r))).symm.le.trans
      (ENNReal.ofReal_le_ofReal (hb x r hr))
  have h := withDensity_mono hu
  rw [Measure.withDensity_rnDeriv_eq _ _ hv, withDensity_const] at h
  have hs : ∀ᵐ x ∂μ, x ∈ testCell m := ha.ae_le
    (ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico))
  have hr := Measure.restrict_mono (Subset.refl (testCell m)) h
  rwa [Measure.restrict_eq_self_of_ae_mem hs, Measure.restrict_smul] at hr

theorem planar_bound {μ : Measure (Cell 2)} [IsFiniteMeasure μ] (ha : μ ≪ torusVolume 2)
    {C : ℝ} (hb : ∀ x : Cell 2, ∀ r ∈ Ioc (0:ℝ) 1, μ.real (closedBall x r) ≤ C * r^2) :
    μ ≤ ENNReal.ofReal (C / 4) • torusVolume 2 := by
  exact domination ha fun x r hr => (hb x r hr).trans_eq (by ring)

end

end Shear

end JabinWang
