import JabinWang.ShearGaussian
import JabinWang.ShearRecovery
import JabinWang.ShearVisit

/-!
# A uniform bound for transverse densities at positive times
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

theorem site_probability (hn : ∀ᵐ x ∂base N m, 0 ≤ p x) (hp : (∫ x, p x ∂base N m) = 1)
    (i : Fin N) : IsProbabilityMeasure (site i p) := by
  haveI := lawOfDensity_probability hn hp
  exact Measure.isProbabilityMeasure_map (observe i).continuous.measurable.aemeasurable

theorem site_mem (p : State N m → ℝ) (i : Fin N) :
    ∀ᵐ y ∂site i p, y ∈ testCell m :=
  (ae_map_iff (observe i).continuous.measurable.aemeasurable
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico)).mpr (face_mem p i)

namespace Spectrum

variable (h : Spectrum ρ σ T)
include h

theorem coefficients (i : Fin N) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ n,
      coeff (site i (ρ t)) n = (heatMultiplier (σ*t) n : ℂ) * coeff (site i (ρ 0)) n := by
  refine ae_all_iff.mpr fun n => ?_
  haveI := site_probability h.initial.1 h.initial.2 i
  filter_upwards [h.probability,h.decay _ (waveC_test n) _ (waveC_lap n) i,
    h.decay _ (waveS_test n) _ (waveS_lap n) i] with t ht hc hs
  haveI := site_probability ht.1 ht.2 i
  have hm : ∀ t, Measurable (ρ t) := fun _ => h.measurable.of_uncurry_left
  rw [coeff_parts,coeff_parts,site_moment (hm t) ht.1 i (waveC_test _),
    site_moment (hm t) ht.1 i (waveS_test _),site_moment (hm 0) h.initial.1 i (waveC_test _),
    site_moment (hm 0) h.initial.1 i (waveS_test _),hc,hs,heatMultiplier,
    show -(σ*t) * eigenvalue n = -(σ * eigenvalue n) * t by ring]
  push_cast
  ring

theorem coefficient_bound (hσ : 0 < σ) (s : ℝ) (i : Fin N) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), s ≤ t → ∀ n,
      ‖coeff (site i (ρ t)) n‖ ≤ heatMultiplier (σ*s) n := by
  haveI := site_probability h.initial.1 h.initial.2 i
  filter_upwards [h.coefficients i] with t ht
  intro hst n
  rw [ht,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ heatMultiplier (σ*t) n from (exp_pos _).le)]
  exact (mul_le_of_le_one_right (exp_pos _).le (coeff_bound n)).trans
    (multiplier_mono (mul_le_mul_of_nonneg_left hst hσ.le) n)

/-- The estimate is independent of the initial concentration, drift,
interaction and particle count. -/
theorem smoothing (hσ : 0 < σ) (hs : 0 < s) (i : Fin N) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), s ≤ t →
      let μ := site i (ρ t)
      Continuous (reconstructed μ) ∧
      μ = lawOfDensity (torusVolume m) (reconstructed μ) ∧
      (∀ y, ‖reconstructed μ y‖ ≤ gaussianBound m (σ*s)) ∧
      μ ≤ ENNReal.ofReal (gaussianBound m (σ*s)) • torusVolume m := by
  have hsum := multiplier_summable m (mul_pos hσ hs)
  filter_upwards [h.probability,h.coefficient_bound hσ s i] with t ht hb
  intro hst μ
  haveI : IsProbabilityMeasure μ := site_probability ht.1 ht.2 i
  have he := reconstruct (site_mem (ρ t) i) hsum (hb hst)
  have hu := reconstructed_bound hsum (hb hst)
  exact ⟨reconstructed_continuous hsum (hb hst),he,hu,
    he.trans_le (cell_domination (fun y => (le_abs_self _).trans (hu y)))⟩

end Spectrum

end

end Shear

end JabinWang
