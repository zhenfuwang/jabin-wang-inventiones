import JabinWang.WeakTimeBalance
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Time tests supported before the final time

The scalar distributional identity with its initial trace yields the
integrated identity on each interior slab. An integrable source through
the endpoint permits the same conclusion on the closed slab.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped ContDiff Topology

variable {u t : ℝ} {p w η : ℝ → ℝ}

/-- An ordinary smooth time test, allowed to be nonzero at time zero. -/
structure EarlyTest (t : ℝ) (η : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ η
  compact : HasCompactSupport η
  before : tsupport η ⊆ Iio t

theorem EarlyTest.terminal (h : EarlyTest t η) : η t = 0 :=
  image_eq_zero_of_notMem_tsupport fun ht => (lt_irrefl t) (h.before ht)

theorem EarlyTest.mul (h : EarlyTest t η) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    EarlyTest t (fun s => η s * g s) :=
  ⟨h.smooth.mul hg, h.compact.mul_right, tsupport_mul_subset_left.trans h.before⟩

theorem early_cutoff (hu : 0 ≤ u) (hut : u < t) :
    ∃ χ, EarlyTest t χ ∧ ∀ s ∈ Icc 0 u, χ =ᶠ[𝓝 s] 1 := by
  obtain ⟨v, huv, hvt⟩ := exists_between hut
  obtain ⟨a, hua, hav⟩ := exists_between huv
  let χ : ContDiffBump (0 : ℝ) := ⟨a, v, hu.trans_lt hua, hav⟩
  refine ⟨χ, ⟨χ.contDiff, χ.hasCompactSupport, ?_⟩, ?_⟩
  · rw [χ.tsupport_eq]
    intro x hx
    have h : |x| ≤ v := by simpa [Metric.mem_closedBall, Real.dist_eq, χ] using hx
    exact ((le_abs_self x).trans h).trans_lt hvt
  · intro s hs
    apply χ.eventuallyEq_one_of_mem_ball
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg hs.1, χ] using hs.2.trans_lt hua

/-- Countably many shorter slabs suffice for any almost everywhere
conclusion. The terminal singleton has zero Lebesgue measure. -/
theorem ae_Icc_of_interior {P : ℝ → Prop}
    (h : ∀ u ∈ Ioo 0 t, ∀ᵐ s ∂volume.restrict (Icc 0 u), P s) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), P s := by
  have hr (q : ℚ) : ∀ᵐ s ∂(volume : Measure ℝ),
      (q : ℝ) ∈ Ioo 0 t → s ∈ Icc 0 (q : ℝ) → P s := by
    by_cases hq : (q : ℝ) ∈ Ioo 0 t
    · exact (ae_imp_of_ae_restrict (h _ hq)).mono fun _ hs _ => hs
    · exact ae_of_all _ fun _ hq' => (hq hq').elim
  rw [← restrict_Ico_eq_restrict_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ico, ae_restrict_of_ae (ae_all_iff.mpr hr)]
    with s hs hh
  obtain ⟨q, hsq, hqt⟩ := exists_rat_btwn hs.2
  exact hh q ⟨hs.1.trans_lt hsq, hqt⟩ ⟨hs.1, hsq.le⟩

/-- Local integrability follows from finite pairings with time cutoffs. -/
theorem intervalIntegrable_of_early (hu : 0 ≤ u) (hut : u < t)
    (h : ∀ η, EarlyTest t η → IntervalIntegrable (fun s => w s * η s) volume 0 t) :
    IntervalIntegrable w volume 0 u := by
  obtain ⟨χ, hc, he⟩ := early_cutoff hu hut
  have hi := (h χ hc).mono_set (show uIcc 0 u ⊆ uIcc 0 t by
    rw [uIcc_of_le hu, uIcc_of_le (hu.trans hut.le)]
    exact Icc_subset_Icc_right hut.le)
  refine hi.congr_ae (ae_restrict_of_forall_mem measurableSet_uIoc ?_)
  intro s hs
  rw [uIoc_of_le hu] at hs
  simpa using congrArg (w s * ·) (he s (Ioc_subset_Icc_self hs)).eq_of_nhds

/-- Weak testing with compact support before the terminal time. -/
def InteriorBalance (p w : ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ η, EarlyTest t η →
    (∫ s in (0 : ℝ)..t, (p s - p 0) * deriv η s) = -(∫ s in (0 : ℝ)..t, w s * η s)

private theorem shorten {F f : ℝ → ℝ} (hu : 0 ≤ u) (hut : u ≤ t)
    (he : EqOn F f (Icc 0 u)) (hz : ∀ s, u < s → F s = 0) :
    (∫ s in (0 : ℝ)..t, F s) = ∫ s in (0 : ℝ)..u, f s := by
  rw [intervalIntegral.integral_of_le (hu.trans hut), intervalIntegral.integral_of_le hu]
  have hh : F =ᵐ[volume.restrict (Ioc 0 t)] (Ioc 0 u).indicator f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    by_cases h : s ≤ u
    · rw [indicator_of_mem (show s ∈ Ioc 0 u from ⟨hs.1, h⟩)]
      exact he ⟨hs.1.le, h⟩
    · rw [indicator_of_notMem (show s ∉ Ioc 0 u from fun hm => h hm.2)]
      exact hz s (lt_of_not_ge h)
  rw [integral_congr_ae hh, integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, inter_eq_self_of_subset_left
      (Ioc_subset_Ioc_right hut)]

/-- Test against the backward primitive on the interior slab. The left
cutoff preserves the initial pairing. -/
private theorem InteriorBalance.duality (h : InteriorBalance p w t)
    (hu : 0 ≤ u) (hut : u < t) (hw : IntervalIntegrable w volume 0 u)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ Ioo 0 u) :
    (∫ s in (0 : ℝ)..u, (p s - p 0) * g s) =
      ∫ s in (0 : ℝ)..u, (∫ q in (0 : ℝ)..s, w q) * g s := by
  let H := fun s => ∫ q in s..u, g q
  have hd (s : ℝ) : HasDerivAt H (-g s) s :=
    intervalIntegral.integral_hasDerivAt_left (hg.continuous.intervalIntegrable _ _)
      (hg.continuous.stronglyMeasurableAtFilter _ _) hg.continuous.continuousAt
  have hc : ContDiff ℝ ∞ H := by
    rw [contDiff_infty_iff_deriv, show deriv H = fun s => -g s from funext fun s => (hd s).deriv]
    exact ⟨fun s => (hd s).differentiableAt, hg.neg⟩
  obtain ⟨χ, hχ, hχe⟩ := early_cutoff hu hut
  let η := fun s => χ s * H s
  have he (s) (h : s ∈ Icc 0 u) : η =ᶠ[𝓝 s] H := by
    filter_upwards [hχe s h] with x hx
    simp only [η, hx, Pi.one_apply, one_mul]
  have hz (s) (h : u < s) : η s = 0 := by
    have heq : EqOn g (fun _ => 0) (uIcc s u) := by
      rw [uIcc_of_ge h.le]
      intro x hx
      exact notMem_tsupport_iff_eventuallyEq.mp
        (show x ∉ tsupport g from fun h' => (hs h').2.not_ge hx.1) |>.eq_of_nhds
    simp [η, H, intervalIntegral.integral_congr heq]
  have hdz (s) (h : u < s) : deriv η s = 0 := by
    have heq : η =ᶠ[𝓝 s] (fun _ => 0) := by
      filter_upwards [lt_mem_nhds h] with x hx
      exact hz x hx
    rw [heq.deriv_eq, deriv_const]
  have htest := h η (hχ.mul hc)
  rw [shorten (f := fun s => (p s - p 0) * -g s) hu hut.le
    (fun s hs => by rw [(he s hs).deriv_eq, (hd s).deriv])
    (fun s hs => by rw [hdz s hs, mul_zero]),
    shorten (f := fun s => w s * H s) hu hut.le
      (fun s hs => by rw [(he s hs).eq_of_nhds])
      (fun s hs => by rw [hz s hs, mul_zero])] at htest
  simp only [mul_neg, intervalIntegral.integral_neg, neg_inj] at htest
  exact htest.trans (integral_past_future hu hw (hg.continuous.intervalIntegrable _ _)).symm

/-- Recover the endpoint formula at almost every interior time. -/
theorem InteriorBalance.endpoints (h : InteriorBalance p w t)
    (hu : 0 ≤ u) (hut : u < t)
    (hp : IntervalIntegrable p volume 0 u) (hw : IntervalIntegrable w volume 0 u) :
    ∀ᵐ s ∂volume.restrict (Icc 0 u), p s - p 0 = ∫ q in (0 : ℝ)..s, w q := by
  let W (s : ℝ) := ∫ q in (0 : ℝ)..s, w q
  let μ := volume.restrict (Ioc 0 u)
  let f := fun s => (p s - p 0) - W s
  have hW : IntervalIntegrable W volume 0 u :=
    (intervalIntegral.continuousOn_primitive_interval' hw left_mem_uIcc).intervalIntegrable
  have hi : Integrable f μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mp
    ((hp.sub intervalIntegrable_const).sub hW)
  have he : ∀ᵐ s ∂μ, s ∈ Ioo 0 u → f s = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hi.locallyIntegrable.locallyIntegrableOn _)
    intro g hg _ hs
    have hh : (∫ s in (0 : ℝ)..u, f s * g s) = 0 := by
      simp only [f, sub_mul (p _ - p 0) (W _)]
      rw [intervalIntegral.integral_sub
        ((hp.sub intervalIntegrable_const).mul_continuousOn hg.continuous.continuousOn)
        (hW.mul_continuousOn hg.continuous.continuousOn), sub_eq_zero]
      exact h.duality hu hut hw hg hs
    rw [intervalIntegral.integral_of_le hu] at hh
    simpa only [μ, smul_eq_mul, mul_comm] using hh
  have ho : ∀ᵐ s ∂μ, s ∈ Ioo 0 u := by
    unfold μ
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  rw [← restrict_Ioc_eq_restrict_Icc]
  filter_upwards [ho, he] with s hs hs'
  exact sub_eq_zero.mp (hs' hs)

/-- With an integrable source, time tests vanishing at the endpoint
give the same balance as the primitive identity. -/
theorem balance_of_endpoints (hu : 0 ≤ u) (hw : IntervalIntegrable w volume 0 u)
    (he : ∀ᵐ s ∂volume.restrict (Icc 0 u), p s - p 0 = ∫ q in (0 : ℝ)..s, w q)
    (hη : ContDiff ℝ ∞ η) (hend : η u = 0) :
    (∫ s in (0 : ℝ)..u, (p s - p 0) * deriv η s) = -(∫ s in (0 : ℝ)..u, w s * η s) := by
  have hi (q : ℝ) : IntervalIntegrable (deriv η) volume q u :=
    (hη.continuous_deriv (by simp)).intervalIntegrable _ _
  have hd (q : ℝ) : (∫ s in q..u, deriv η s) = -η q := by
    rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => hη.differentiable (by simp) x)
      (hi q), hend, zero_sub]
  refine Eq.trans ?_ ((integral_past_future hu hw (hi 0)).trans ?_)
  · apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hu, restrict_Ioc_eq_restrict_Icc]
    filter_upwards [he] with s hs
    rw [hs]
  · simp_rw [hd, mul_neg, intervalIntegral.integral_neg]

/-- Restrict to any shorter slab, also allowing the entire interval
when the right hand side is integrable up to the terminal time. -/
theorem InteriorBalance.extend (h : InteriorBalance p w t)
    (hu : 0 ≤ u) (hut : u ≤ t)
    (hp : IntervalIntegrable p volume 0 u) (hw : IntervalIntegrable w volume 0 u)
    (hη : ContDiff ℝ ∞ η) (hend : η u = 0) :
    (∫ s in (0 : ℝ)..u, (p s - p 0) * deriv η s) = -(∫ s in (0 : ℝ)..u, w s * η s) := by
  refine balance_of_endpoints hu hw (ae_Icc_of_interior ?_) hη hend
  intro v hv
  have hs : uIcc 0 v ⊆ uIcc 0 u := by
    rw [uIcc_of_le hu, uIcc_of_le hv.1.le]
    exact Icc_subset_Icc_right hv.2.le
  exact h.endpoints hv.1.le (hv.2.trans_le hut) (hp.mono_set hs) (hw.mono_set hs)

end JabinWang
