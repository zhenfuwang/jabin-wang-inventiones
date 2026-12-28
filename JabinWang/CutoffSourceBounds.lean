import JabinWang.InteriorSourceBounds
import JabinWang.InviscidObservable

/-!
# Estimates for an integrable generator under compact testing
-/

namespace JabinWang

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace Inviscid.CutoffSource

variable {N d : ℕ} {ρ : ℝ → (Fin N → Cell d) → ℝ}
  {φ g : ℝ × (Fin N → Cell d) → ℝ} {T : ℝ}

theorem shorten (h : CutoffSource ρ φ g T) {s : ℝ} (hs : s ≤ T) :
    CutoffSource ρ φ g s := by
  intro η hη
  obtain ⟨hi,he⟩ := h η ⟨hη.smooth,hη.compact,hη.before.trans (Iio_subset_Iio hs)⟩
  refine ⟨hi.mono_measure (particleLaw_mono _ _ hs),?_⟩
  rw [integral_particleLaw_extend hs]
  · exact he
  intro z hz
  have hn : z.1 ∉ tsupport η := fun hm => (hη.before hm).not_ge hz.le
  simp [deriv,fderiv_of_notMem_tsupport ℝ hn,image_eq_zero_of_notMem_tsupport hn]

/-- Measurability follows from the space-time tests themselves. -/
theorem measurable_source (h : CutoffSource ρ φ g T) (hT : 0 < T) :
    AEStronglyMeasurable g (particleLaw (jointVolume N d) ρ T) := by
  let s (n : ℕ) := T - T * (1 / ((n:ℝ) + 1))
  have hs (n) : s n ∈ Ico 0 T := by
    refine ⟨sub_nonneg.mpr (mul_le_of_le_one_right hT.le ?_), sub_lt_self _ (by positivity)⟩
    exact div_le_self zero_le_one (by simp)
  have ht : Tendsto s atTop (𝓝 T) := by
    simpa [s] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul T).const_sub T
  choose η hη he using fun n => early_cutoff (hs n).1 (hs n).2
  have hm (n) := (h (η n) (hη n)).1.aestronglyMeasurable
  refine aestronglyMeasurable_of_tendsto_ae atTop hm ?_
  have ha : ∀ᵐ z ∂particleLaw (jointVolume N d) ρ T, z.1 ∈ Ioo 0 T := by
    apply (withDensity_absolutelyContinuous _ _).ae_le
    apply Measure.quasiMeasurePreserving_fst.ae
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [ha] with z hz
  apply tendsto_const_nhds.congr'
  filter_upwards [ht.eventually (lt_mem_nhds hz.2)] with n hn
  have he' := he n z.1 ⟨hz.1.le,hn.le⟩
  have ho : η n z.1 = 1 := he'.eq_of_nhds
  rw [ho,he'.deriv_eq,show deriv (1 : ℝ → ℝ) z.1 = 0 from deriv_const _ _]
  simp

/-- An integrable generator controls the initial pairing from both
sides, with no endpoint condition on the particle equation. -/
theorem initial_bounds (h : CutoffSource ρ φ g T) (hp : ProbabilityData ρ T)
    (hT : 0 < T) (hφ : MovingConfiguration φ) (hn : ∀ z, 0 ≤ φ z)
    (hi : Integrable g (particleLaw (jointVolume N d) ρ T)) :
    let μ := particleLaw (jointVolume N d) ρ T
    let p := ∫ x, ρ 0 x * φ (0,x) ∂jointVolume N d
    (-(∫ z, g z ∂μ) ≤ p ∧ p ≤ (∫ z, |g z| ∂μ) + T⁻¹ * (∫ z, φ z ∂μ)) := by
  intro μ p
  haveI := hp.spacetime_finite le_rfl
  have hb := h.balance hp hT.le hφ
  obtain ⟨hg,hv⟩ := hp.spacetime_integral (right_mem_Icc.mpr hT.le) hi
  obtain ⟨he,hw⟩ := hp.spacetime_integral (right_mem_Icc.mpr hT.le)
    (continuous_particle_integrable hφ.smooth.continuous)
  rw [hg,he]
  refine ⟨hb.forward hT hw hv ?_,hb.backward hT hw hv ?_⟩
  · exact hp.probability.mono fun _ hs => integral_nonneg_of_ae
      (hs.1.mono fun _ hx => mul_nonneg hx (hn _))
  intro s hs
  have hle := particleLaw_mono (jointVolume N d) ρ hs.2
  rw [← (hp.spacetime_integral hs (hi.mono_measure hle)).1]
  exact (neg_le_abs _).trans (abs_integral_le_integral_abs.trans
    (integral_mono_measure hle (ae_of_all _ fun _ => abs_nonneg _) hi.abs))

end Inviscid.CutoffSource

end

end JabinWang
