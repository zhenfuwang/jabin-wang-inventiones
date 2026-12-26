import JabinWang.JointTestDensity
import JabinWang.VersionEquation

/-!
# From the space-time distributional gradient to almost every slice

Test a single configuration partial against a smooth periodic function
and a time cutoff supported inside the interval. The finite Fisher
integral gives local integrability of the two scalar pairings. The
fundamental lemma in time yields a test-dependent exceptional set.
Separability then gives one exceptional set for all joint tests.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped ContDiff Topology RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The spatial gradient in distributions, tested with products in
time and configuration. Both spatial pairings use cell volume. -/
def DistributionGradient (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E) (t : ℝ) : Prop :=
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  ∀ i j φ, JointPeriodicTest φ → ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η →
    HasCompactSupport η → tsupport η ⊆ Ioo 0 t →
    (∫ s in Ioc 0 t, η s * ((∫ x, ρ s x * jointPartial i j φ x ∂m) +
      (∫ x, ⟪w i (s, x), e j⟫ * φ x ∂m))) = 0

variable {ρ q : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {t s : ℝ}

theorem DistributionGradient.congr (h : DistributionGradient ρ w e t)
    (he : ParticleVersion ρ q t) : DistributionGradient q w e t := by
  unfold DistributionGradient
  intro m i j φ hφ η hη hc hs
  refine Eq.trans (integral_congr_ae ?_) (h i j φ hφ η hη hc hs)
  rw [restrict_Ioc_eq_restrict_Icc]
  filter_upwards [he.agree] with u hu
  have hh : (∫ x, q u x * jointPartial i j φ x ∂m) =
      ∫ x, ρ u x * jointPartial i j φ x ∂m :=
    integral_congr_ae (hu.symm.mul (ae_eq_refl _))
  rw [hh]

theorem distributionGradient_of_joint
    (h : ∀ᵐ s ∂volume.restrict (Icc 0 t), JointGradient ρ w e s) :
    DistributionGradient ρ w e t := by
  unfold DistributionGradient
  intro m i j φ hφ η _ _ _
  refine integral_eq_zero_of_ae ?_
  rw [restrict_Ioc_eq_restrict_Icc]
  filter_upwards [h] with s hs
  unfold jointPartial
  rw [hs i j φ hφ, neg_add_cancel, mul_zero, Pi.zero_apply]

theorem integrable_configuration_density (hm : Measurable (Function.uncurry ρ))
    (hp : ∀ s x, 0 ≤ ρ s x)
    (hmass : ∀ u ∈ Icc 0 s, (∫ x, ρ u x ∂Measure.pi fun _ => torusVolume d) = 1) :
    Integrable (Function.uncurry ρ)
      ((volume.restrict (Ioc 0 s)).prod (Measure.pi fun _ => torusVolume d)) := by
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact integrable_of_integral_eq_one (hmass u (Ioc_subset_Icc_self hu))
  · refine (integrable_const (1 : ℝ)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    simpa only [Function.uncurry_apply_pair, Real.norm_of_nonneg (hp _ _)] using
      (hmass u (Ioc_subset_Icc_self hu)).symm

/-- A distributional identity for every cutoff on the open interval
yields an almost everywhere identity with no endpoint condition. -/
theorem ae_zero_of_prefix_tests {g : ℝ → ℝ}
    (hi : ∀ᵐ s ∂volume.restrict (Icc 0 t), Integrable g (volume.restrict (Ioc 0 s)))
    (h : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo 0 t →
      (∫ u in Ioc 0 t, η u * g u) = 0) :
    ∀ᵐ u ∂volume.restrict (Icc 0 t), g u = 0 := by
  let μ := volume.restrict (Ioc 0 t)
  have hloc : LocallyIntegrableOn g (Ioo 0 t) μ := by
    intro u hu
    obtain ⟨s, hs, hus⟩ := (Measure.dense_of_ae (ae_imp_of_ae_restrict hi)).exists_mem_open
      isOpen_Ioo (nonempty_Ioo.mpr hu.2)
    have hs' : s ∈ Icc 0 t := ⟨(hu.1.trans hus.1).le, hus.2.le⟩
    refine ⟨Ioc 0 s, mem_nhdsWithin_of_mem_nhds (Ioc_mem_nhds hu.1 hus.1), ?_⟩
    unfold μ IntegrableOn
    rw [Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Ioc_right hus.2.le)]
    exact hs hs'
  have he : ∀ᵐ u ∂μ, u ∈ Ioo 0 t → g u = 0 :=
    isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc h
  have ho : ∀ᵐ u ∂μ, u ∈ Ioo 0 t := by
    unfold μ
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  rw [← restrict_Ioc_eq_restrict_Icc]
  exact (ho.and he).mono fun _ hu => hu.2 hu.1

/-- The weak gradient from Definition 2 has the simultaneous slice
identity needed to test the singular interactions. -/
theorem DistributionGradient.slices (h : DistributionGradient ρ w e t)
    (hm : Measurable (Function.uncurry ρ)) (hp : ∀ s x, 0 ≤ ρ s x)
    (hmass : ∀ s ∈ Icc 0 t, (∫ x, ρ s x ∂Measure.pi fun _ => torusVolume d) = 1)
    (he : Orthonormal ℝ e)
    (hf : ∀ᵐ s ∂volume.restrict (Icc 0 t), FisherData ρ w s) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), JointGradient ρ w e s := by
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  have hr (s) (hs : s ∈ Icc 0 t) := integrable_configuration_density hm hp
    (s := s) (fun u hu => hmass u (Icc_subset_Icc_right hs.2 hu))
  refine jointGradient_of_testwise ?_ ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact integrable_of_integral_eq_one (hmass s hs)
  · intro i j
    apply ae_of_ae_prefixes
    filter_upwards [hf, ae_restrict_mem measurableSet_Icc] with s hfs hs
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact (hfs.integrable_inner hp he (hr s hs) i j).prod_right_ae
  · intro i j φ hφ
    let g := fun s => (∫ x, ρ s x * jointPartial i j φ x ∂m) +
        (∫ x, ⟪w i (s, x), e j⟫ * φ x ∂m)
    have hi : ∀ᵐ s ∂volume.restrict (Icc 0 t), Integrable g (volume.restrict (Ioc 0 s)) := by
      filter_upwards [hf, ae_restrict_mem measurableSet_Icc] with s hfs hs
      have ha := (hr s hs).mul_of_top_left (joint_memLp_top (partial_joint hφ i j))
      have hb := (hfs.integrable_inner hp he (hr s hs) i j).mul_of_top_left (joint_memLp_top hφ)
      exact ha.integral_prod_left.add hb.integral_prod_left
    exact (ae_zero_of_prefix_tests hi (h i j φ hφ)).mono fun _ hu => eq_neg_of_add_eq_zero_left hu

end JabinWang
