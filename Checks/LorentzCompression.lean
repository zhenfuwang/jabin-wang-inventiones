import JabinWang.LorentzTranslation
import JabinWang.LorentzKernel
import Checks.UnboundedInteraction

/-!
# Weak L² velocity with weak L² divergence

Put a centered inverse square root in the horizontal component and its
centered primitive in the vertical component. The divergence equals
the horizontal component. Neither has a finite second moment, and the
two potentials of Theorem 1 follow from the same endpoint estimate.
-/

namespace JabinWang.Checks.LorentzCompression
open MeasureTheory Set Real
open scoped ENNReal

private noncomputable abbrev circle := (volume : Measure ℝ).restrict (Ico 0 1)

theorem profile_tail : LorentzBound circle 2 singularProfile 1 := by
  refine ⟨zero_lt_one, singularProfile_measurable, fun t ht => ?_⟩
  have hm : circle {x | t ≤ |singularProfile x|} ≤ circle (Icc 0 ((1 / t) ^ 2)) := by
    apply measure_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    intro h
    refine ⟨hx.1, ?_⟩
    rcases hx.1.eq_or_lt with he | hp
    · rw [← he]
      positivity
    have hs : t ^ 2 ≤ |singularProfile x| ^ 2 := pow_le_pow_left₀ ht.le h _
    rw [sq_abs, singularProfile, Int.fract_eq_self.mpr hx,
      ← Real.rpow_mul_natCast hp.le, show (-1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num,
      Real.rpow_neg_one] at hs
    rw [one_div, inv_pow]
    exact (le_inv_comm₀ hp (by positivity)).mpr hs
  have hh := hm.trans (Measure.restrict_le_self _)
  rw [Real.volume_Icc, sub_zero] at hh
  exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hh).trans_eq
    (ENNReal.toReal_ofReal (sq_nonneg _))

noncomputable def D (x : Cell 2) := circleCentered singularProfile (x 1)

noncomputable def g := circlePrimitive singularProfile

noncomputable def K (i : Fin 2) (x : Cell 2) :=
  if i = 0 then D x else circleCentered g (x 1)

theorem D_tail : LorentzBound (torusVolume 2) 2 D (1 + |circleMean singularProfile|) :=
  (profile_tail.comp shear_projection).sub_const _

theorem not_two : ¬ MemLp D 2 (torusVolume 2) := by
  have he : D = inverseRootKernel 0 := by
    funext x
    simp [inverseRootKernel, shearInteraction, D]
  rw [he]
  exact inverseRootKernel_not_memLp

private theorem mean {u : ℝ → ℝ} (hi : Integrable u circle) :
    (∫ x, circleCentered u (x 1) ∂torusVolume 2) = 0 := by
  have hp := shear_projection
  have h := (circleCentered_integrable hi).aestronglyMeasurable
  rw [← hp.map_eq] at h
  rw [← integral_map hp.measurable.aemeasurable h, hp.map_eq]
  exact circleCentered_mean hi

theorem mean_zero (i : Fin 2) : (∫ x, K i x ∂torusVolume 2) = 0 := by
  obtain ⟨hm, B, hb⟩ := circlePrimitive_bounded singularProfile_integrable
  have hi : Integrable g circle :=
    Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all _ hb)
  fin_cases i
  · simpa [K, D] using mean singularProfile_integrable
  · simpa [K] using mean hi

theorem divergence (φ : Cell 2 → ℝ) (hφ : PeriodicTest φ) :
    kernelDiv (functionKernel K) () φ = ∫ x, D x * φ x ∂torusVolume 2 := by
  have hh := coordinate_transverse (circleCentered_integrable singularProfile_integrable)
    (show (1 : Fin 2) ≠ 0 by decide) hφ
  have hv : (∫ x, circleCentered g (x 1) * cellPartial 1 φ x ∂torusVolume 2) =
      ∫ x, g (x 1) * cellPartial 1 φ x ∂torusVolume 2 := by
    obtain ⟨hm, B, hb⟩ := circlePrimitive_bounded singularProfile_integrable
    have hi : Integrable g circle :=
      Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all _ hb)
    simp only [circleCentered, sub_mul]
    rw [integral_sub ((hφ.partial 1).integrable_mul_right (integrable_coordinate hi 1))
      ((hφ.partial 1).integrable.const_mul _), integral_const_mul, hφ.integral_partial,
      mul_zero, sub_zero]
  simp only [kernelDiv, functionKernel, Fin.sum_univ_two, K, if_true, one_ne_zero, if_false,
    D, hh, zero_add, hv]
  exact (coordinate_parts singularProfile_integrable 1 hφ).symm

theorem weak_data : ∃ B L, LorentzKernel K D B L := by
  obtain ⟨hm, B, hb⟩ := circlePrimitive_bounded singularProfile_integrable
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb 0)
  have hg : LorentzBound (torusVolume 2) 2 (fun x => g (x 1)) (B + 1) :=
    LorentzBound.of_bounded 2 (by positivity) (hm.comp (measurable_pi_apply 1))
      (ae_of_all _ fun x => (hb _).trans (by linarith))
  let A := 1 + |circleMean singularProfile|
  let C := B + 1 + |circleMean g|
  have hp (b : Fin 2 → ℤ) : Function.Periodic D (fun j => (b j : ℝ)) := by
    intro x
    simp only [D, circleCentered, Pi.add_apply, singularProfile_periodic (b 1) (x 1)]
  refine ⟨max A C, _, ⟨fun i => ?_, mean_zero, fun i b => ?_, D_tail, hp, divergence⟩⟩
  · fin_cases i
    · simpa [K] using D_tail.mono (le_max_left A C)
    · simpa [K, circleCentered] using (hg.sub_const (circleMean g)).mono (le_max_right A C)
  · intro x
    simp only [K, hp b x, Pi.add_apply, circleCentered, g,
      circlePrimitive_periodic singularProfile (b 1) (x 1)]

theorem endpoint :
    ¬ MemLp (K 0) 2 (torusVolume 2) ∧ ¬ MemLp D 2 (torusVolume 2) ∧
    NegSobolev (functionKernel K) ∧ NegSobolev (kernelDiv (functionKernel K)) ∧
    (∀ i, AbsolutePotential (K i)) ∧ AbsolutePotential D := by
  obtain ⟨_, _, h⟩ := weak_data
  exact ⟨not_two, not_two, h.mem (by decide), h.div_mem (by decide),
    fun i => (h.velocity i).absolutePotential (by decide), h.divergence.absolutePotential (by decide)⟩

end JabinWang.Checks.LorentzCompression
