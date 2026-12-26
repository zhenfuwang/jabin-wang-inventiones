import JabinWang.TimePrimitive
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Reflection across the two time traces

Reflect the path at zero and at the final time, then freeze each reflected
branch once it reaches the same interior time. The path is continuous at
the four joins. In the weak derivative the reflected branches have a minus
sign and the constant tails contribute zero.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped ContDiff

/-- A time in the original interval, using the interior value at `a` on the tails. -/
noncomputable def reflectedTime (T a s : ℝ) : ℝ :=
  if s < 0 then min (-s) a else if s ≤ T then s else max (2 * T - s) a

/-- Orientation of each branch. Values at the joins are chosen to preserve
the given derivative throughout the closed original interval. -/
noncomputable def reflectedSign (T a s : ℝ) : ℝ :=
  if s < -a then 0 else if s < 0 then -1 else if s ≤ T then 1 else
    if s ≤ 2 * T - a then -1 else 0

variable {T a s : ℝ}

theorem reflectedTime_mem (ha : a ∈ Ioo 0 T) (s : ℝ) : reflectedTime T a s ∈ Icc 0 T := by
  unfold reflectedTime
  split_ifs with h h'
  · exact ⟨le_min (by linarith) ha.1.le, (min_le_right _ _).trans ha.2.le⟩
  · exact ⟨le_of_not_gt h, h'⟩
  · exact ⟨ha.1.le.trans (le_max_right _ _), max_le (by linarith) ha.2.le⟩

theorem reflectedTime_eq (hs : s ∈ Icc 0 T) (a : ℝ) : reflectedTime T a s = s := by
  rw [reflectedTime, if_neg (not_lt.mpr hs.1), if_pos hs.2]

theorem reflectedSign_eq (ha : a ∈ Ioo 0 T) (hs : s ∈ Icc 0 T) :
    reflectedSign T a s = 1 := by
  rw [reflectedSign, if_neg (not_lt.mpr ((neg_nonpos.mpr ha.1.le).trans hs.1)),
    if_neg (not_lt.mpr hs.1), if_pos hs.2]

theorem abs_reflectedSign_le (T a s : ℝ) : |reflectedSign T a s| ≤ 1 := by
  unfold reflectedSign
  split_ifs <;> norm_num

theorem continuous_reflectedTime (ha : a ∈ Ioo 0 T) : Continuous (reflectedTime T a) := by
  have hT := ha.1.trans ha.2
  unfold reflectedTime
  refine Continuous.if ?_ (continuous_id.neg.min continuous_const)
    (Continuous.if ?_ continuous_id ((continuous_const.sub continuous_id).max continuous_const))
  · intro s hs
    change s ∈ frontier (Iio (0 : ℝ)) at hs
    rw [frontier_Iio, mem_singleton_iff] at hs
    subst s
    simp [hT.le, ha.1.le]
  · intro s hs
    change s ∈ frontier (Iic T) at hs
    rw [frontier_Iic, mem_singleton_iff] at hs
    subst s
    simp [show 2 * T - T = T by ring, ha.2.le]

theorem measurable_reflectedSign (T a : ℝ) : Measurable (reflectedSign T a) := by
  unfold reflectedSign
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Iic measurable_const
        (Measurable.ite measurableSet_Iic measurable_const measurable_const)))

/-- Reflection preserves null sets on the moving branches. The frozen value
must separately satisfy the property because its preimage has positive measure. -/
theorem ae_reflectedTime {P : ℝ → Prop} (ha : a ∈ Ioo 0 T) (hPa : P a)
    (hP : ∀ᵐ s ∂volume.restrict (Icc 0 T), P s) :
    ∀ᵐ s ∂volume, P (reflectedTime T a s) := by
  rw [ae_restrict_iff' measurableSet_Icc] at hP
  have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
    |>.tendsto_ae.eventually hP
  have hsub := (volume.measurePreserving_sub_left (2 * T)).quasiMeasurePreserving
    |>.tendsto_ae.eventually hP
  filter_upwards [hP, hneg, hsub] with s hs hn ht
  have hm := reflectedTime_mem ha s
  unfold reflectedTime at hm ⊢
  split_ifs at hm ⊢
  · rcases le_total (-s) a with h | h
    · rw [min_eq_left h] at hm ⊢
      exact hn hm
    · rwa [min_eq_right h]
  · exact hs hm
  · rcases le_total (2 * T - s) a with h | h
    · rwa [max_eq_right h]
    · rw [max_eq_left h] at hm ⊢
      exact ht hm

/-- Integration of a derivative on a segment, recording the two boundary values. -/
private structure TimeSegment (w : ℝ → ℝ) (l r u v : ℝ) : Prop where
  integrable : IntervalIntegrable w volume l r
  boundary : (∫ x in l..r, w x) = v - u

namespace TimeSegment
variable {w w' : ℝ → ℝ} {l m r u v z : ℝ}

private theorem trans (h : TimeSegment w l m u v) (h' : TimeSegment w m r v z) :
    TimeSegment w l r u z := by
  refine ⟨h.integrable.trans h'.integrable, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals h.integrable h'.integrable,
    h.boundary, h'.boundary]
  ring

private theorem symm (h : TimeSegment w l r u v) : TimeSegment w r l v u :=
  ⟨h.integrable.symm, by rw [intervalIntegral.integral_symm, h.boundary, neg_sub]⟩

private theorem congr (h : TimeSegment w l r u v) (hl : l ≤ r)
    (he : EqOn w w' (Ioo l r)) : TimeSegment w' l r u v := by
  have he' : w =ᵐ[volume.restrict (uIoc l r)] w' := by
    rw [uIoc_of_le hl, ← restrict_Ioo_eq_restrict_Ioc]
    exact (ae_restrict_mem measurableSet_Ioo).mono fun _ hx => he hx
  exact ⟨h.integrable.congr_ae he',
    (intervalIntegral.integral_congr_ae_restrict he'.symm).trans h.boundary⟩

private theorem reflect (h : TimeSegment w l r u v) (b : ℝ) :
    TimeSegment (fun x => -w (b - x)) (b - r) (b - l) v u := by
  refine ⟨(h.integrable.comp_sub_left b).neg.symm, ?_⟩
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left,
    sub_sub_cancel, sub_sub_cancel, h.boundary, neg_sub]

end TimeSegment

variable {f g ψ : ℝ → ℝ}

private theorem continuousOn_time_path (hT : 0 ≤ T) (hg : IntervalIntegrable g volume 0 T)
    (hf : ∀ s ∈ Icc 0 T, f s = f 0 + ∫ u in (0 : ℝ)..s, g u) :
    ContinuousOn f (Icc 0 T) := by
  have h := intervalIntegral.continuousOn_primitive_interval' hg left_mem_uIcc
  rw [uIcc_of_le hT] at h
  exact (continuousOn_const.add h).congr fun s hs => hf s hs

/-- Integration by parts for a primitive of an integrable source. -/
private theorem primitive_segment (hg : IntervalIntegrable g volume 0 T)
    (hf : ∀ s ∈ Icc 0 T, f s = f 0 + ∫ u in (0 : ℝ)..s, g u)
    (hψ : ContDiff ℝ ∞ ψ) (hs : s ∈ Icc 0 T) :
    TimeSegment (fun x => f x * deriv ψ x + g x * ψ x) 0 s (f 0 * ψ 0) (f s * ψ s) := by
  have hT := hs.1.trans hs.2
  have hg' : IntervalIntegrable g volume 0 s := hg.mono_set (by
    rw [uIcc_of_le hs.1, uIcc_of_le hT]
    exact Icc_subset_Icc_right hs.2)
  have hf' : IntervalIntegrable f volume 0 s :=
    ((continuousOn_time_path hT hg hf).mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
  have hc := hψ.continuous_deriv (by simp)
  have hψ' (q : ℝ) : IntervalIntegrable (deriv ψ) volume q s := hc.intervalIntegrable q s
  have hder (q : ℝ) : (∫ x in q..s, deriv ψ x) = ψ s - ψ q :=
    intervalIntegral.integral_deriv_eq_sub
      (fun x _ => hψ.differentiable (by simp) x) (hψ' q)
  have h₁ := hf'.mul_continuousOn hc.continuousOn
  have h₂ := hg'.mul_continuousOn hψ.continuous.continuousOn
  refine ⟨h₁.add h₂, ?_⟩
  have hswap : (∫ x in (0 : ℝ)..s, f x * deriv ψ x - f 0 * deriv ψ x) =
      ∫ x in (0 : ℝ)..s, g x * ψ s - g x * ψ x := by
    refine Eq.trans ?_ ((integral_past_future hs.1 hg' (hψ' 0)).trans ?_)
    · apply intervalIntegral.integral_congr
      rw [uIcc_of_le hs.1]
      intro x hx
      dsimp only
      rw [← sub_mul, hf x ⟨hx.1, hx.2.trans hs.2⟩, add_sub_cancel_left]
    · simp_rw [hder, mul_sub]
  rw [intervalIntegral.integral_sub h₁ ((hψ' 0).const_mul (f 0)),
    intervalIntegral.integral_const_mul, hder, intervalIntegral.integral_sub
      (hg'.mul_const (ψ s)) h₂, intervalIntegral.integral_mul_const] at hswap
  rw [intervalIntegral.integral_add h₁ h₂, hf s hs]
  linarith only [hswap]

private theorem reflected_segment {l r : ℝ} (hl : l ∈ Icc 0 T) (hr : r ∈ Icc 0 T)
    (hlr : l ≤ r) (b : ℝ) (hg : IntervalIntegrable g volume 0 T)
    (hf : ∀ s ∈ Icc 0 T, f s = f 0 + ∫ u in (0 : ℝ)..s, g u)
    (hψ : ContDiff ℝ ∞ ψ) :
    TimeSegment (fun x => f (b - x) * deriv ψ x + (-1 * g (b - x)) * ψ x)
      (b - r) (b - l) (f r * ψ (b - r)) (f l * ψ (b - l)) := by
  let θ := fun x => ψ (b - x)
  have ht : ContDiff ℝ ∞ θ := hψ.comp (contDiff_const.sub contDiff_id)
  have hd (x : ℝ) : deriv θ x = -deriv ψ (b - x) := by
    have h := (hψ.differentiable (by simp) (b - x)).hasDerivAt.comp x
      ((hasDerivAt_id' x).const_sub b)
    simpa only [mul_neg_one] using h.deriv
  have h := (primitive_segment hg hf ht hl).symm.trans (primitive_segment hg hf ht hr)
  refine (h.reflect b).congr (sub_le_sub_left hlr _) ?_
  intro x _
  dsimp only
  rw [hd]
  unfold θ
  rw [sub_sub_cancel]
  ring

private theorem frozen_segment (hψ : ContDiff ℝ ∞ ψ) (c l r : ℝ) :
    TimeSegment (fun x => c * deriv ψ x) l r (c * ψ l) (c * ψ r) := by
  have hd : IntervalIntegrable (deriv ψ) volume l r :=
    (hψ.continuous_deriv (by simp)).intervalIntegrable _ _
  refine ⟨hd.const_mul _, ?_⟩
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_deriv_eq_sub
    (fun x _ => hψ.differentiable (by simp) x) hd, mul_sub]

/-- The adjacent segments have identical boundary values at each join,
so no point masses arise in the distributional derivative. -/
private theorem reflectedTime_segments (ha : a ∈ Ioo 0 T)
    (hg : IntervalIntegrable g volume 0 T)
    (hf : ∀ s ∈ Icc 0 T, f s = f 0 + ∫ u in (0 : ℝ)..s, g u)
    (hψ : ContDiff ℝ ∞ ψ) {R : ℝ} (hR : 2 * T ≤ R) :
    TimeSegment (fun s => f (reflectedTime T a s) * deriv ψ s +
      (reflectedSign T a s * g (reflectedTime T a s)) * ψ s)
      (-R) R (f a * ψ (-R)) (f a * ψ R) := by
  let w := fun s => f (reflectedTime T a s) * deriv ψ s +
    (reflectedSign T a s * g (reflectedTime T a s)) * ψ s
  have hT := ha.1.trans ha.2
  have ha' := Ioo_subset_Icc_self ha
  have left : TimeSegment w (-R) (-a) (f a * ψ (-R)) (f a * ψ (-a)) := by
    refine (frozen_segment hψ _ _ _).congr (by linarith [ha.2]) ?_
    intro s hs
    have h := hs.2
    simp [w, reflectedTime, reflectedSign, h, show s < 0 by linarith [ha.1],
      min_eq_right (show a ≤ -s by linarith)]
  have before : TimeSegment w (-a) 0 (f a * ψ (-a)) (f 0 * ψ 0) := by
    have h := reflected_segment (left_mem_Icc.mpr hT.le) ha' ha.1.le 0 hg hf hψ
    simp only [zero_sub, neg_zero] at h
    refine h.congr (by linarith [ha.1]) ?_
    intro s hs
    simp [w, reflectedTime, reflectedSign, hs.2, not_lt.mpr hs.1.le,
      min_eq_left (show -s ≤ a by linarith [hs.1])]
  have inside : TimeSegment w 0 T (f 0 * ψ 0) (f T * ψ T) := by
    refine (primitive_segment hg hf hψ (right_mem_Icc.mpr hT.le)).congr hT.le ?_
    intro s hs
    have h := Ioo_subset_Icc_self hs
    simp [w, reflectedTime_eq h a, reflectedSign_eq ha h]
  have after : TimeSegment w T (2 * T - a) (f T * ψ T) (f a * ψ (2 * T - a)) := by
    have h := reflected_segment ha' (right_mem_Icc.mpr hT.le) ha.2.le (2 * T) hg hf hψ
    rw [show 2 * T - T = T by ring] at h
    refine h.congr (by linarith [ha.2]) ?_
    intro s hs
    simp [w, reflectedTime, reflectedSign, not_le.mpr hs.1, hs.2.le,
      show ¬s < 0 by linarith [hs.1], show ¬s < -a by linarith [hs.1, ha.1],
      max_eq_left (show a ≤ 2 * T - s by linarith [hs.2])]
  have right : TimeSegment w (2 * T - a) R (f a * ψ (2 * T - a)) (f a * ψ R) := by
    refine (frozen_segment hψ _ _ _).congr (by linarith [ha.1]) ?_
    intro s hs
    have h : T < s := by linarith [ha.2, hs.1]
    simp [w, reflectedTime, reflectedSign, not_le.mpr h, not_le.mpr hs.1,
      show ¬s < 0 by linarith, show ¬s < -a by linarith [ha.1],
      max_eq_right (show 2 * T - s ≤ a by linarith [hs.1])]
  exact (((left.trans before).trans inside).trans after).trans right

/-- The reflected path has the signed reflected source as its weak time
derivative on the entire line, including both time traces. -/
theorem reflectedTime_weak (ha : a ∈ Ioo 0 T) {f g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 T)
    (hf : ∀ s ∈ Icc 0 T, f s = f 0 + ∫ u in (0 : ℝ)..s, g u)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    (∫ s, f (reflectedTime T a s) * deriv ψ s) =
      -∫ s, (reflectedSign T a s * g (reflectedTime T a s)) * ψ s := by
  obtain ⟨r, hr⟩ := (show IsCompact (tsupport ψ) from hc).isBounded.subset_ball 0
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hr
  let R := max r (2 * T)
  have hR : r ≤ R := le_max_left _ _
  have hs : tsupport ψ ⊆ Ioo (-R) R := hr.trans (Ioo_subset_Ioo (neg_le_neg hR) hR)
  have hleft : ψ (-R) = 0 := by
    by_contra h
    exact lt_irrefl _ (hs (subset_tsupport ψ (Function.mem_support.mpr h))).1
  have hright : ψ R = 0 := by
    by_contra h
    exact lt_irrefl _ (hs (subset_tsupport ψ (Function.mem_support.mpr h))).2
  let u := fun s => f (reflectedTime T a s) * deriv ψ s
  let v := fun s => (reflectedSign T a s * g (reflectedTime T a s)) * ψ s
  have hu : Function.support u ⊆ Ioc (-R) R :=
    (Function.support_mul_subset_right _ _).trans
      (support_deriv_subset.trans (hs.trans Ioo_subset_Ioc_self))
  have hv : Function.support v ⊆ Ioc (-R) R :=
    (Function.support_mul_subset_right _ _).trans ((subset_tsupport ψ).trans
      (hs.trans Ioo_subset_Ioc_self))
  have h := reflectedTime_segments (R := R) ha hg hf hψ (le_max_right r (2 * T))
  have hcont := (continuousOn_time_path (ha.1.trans ha.2).le hg hf).comp_continuous
    (continuous_reflectedTime ha) (reflectedTime_mem ha)
  have hi : IntervalIntegrable u volume (-R) R :=
    (hcont.mul (hψ.continuous_deriv (by simp))).intervalIntegrable _ _
  have hj : IntervalIntegrable v volume (-R) R := by
    have hz : IntervalIntegrable (fun x => u x + v x) volume (-R) R := h.integrable
    simpa using hz.sub hi
  change (∫ s, u s) = -∫ s, v s
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hu,
    ← intervalIntegral.integral_eq_integral_of_support_subset hv]
  apply eq_neg_of_add_eq_zero_left
  rw [← intervalIntegral.integral_add hi hj]
  exact h.boundary.trans (by simp [hleft, hright])

end JabinWang
