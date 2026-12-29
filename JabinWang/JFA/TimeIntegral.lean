import JabinWang.IntegralGronwall
import JabinWang.JFA.Diffusion

/-!
# Iterated integrals and comparison at entropy traces

The comparison uses a continuous upper bound obtained by integrating the
work. It does not assume continuity, or even time integrability, of the
relative entropy. Exceptional times need only be excluded from the
intermediate estimates, provided the endpoint is an entropy trace.
-/

namespace JabinWang.JFA

open MeasureTheory Set Filter
noncomputable section

variable {T t : ℝ}

theorem restrict_interval {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    (hg : IntervalIntegrable g volume 0 T) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable g volume 0 t :=
  hg.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]
                  exact Icc_subset_Icc_right ht.2)

theorem restrict_time {p : ℝ → Prop} (hp : ∀ᵐ s ∂volume.restrict (Icc 0 T), p s)
    (ht : t ∈ Icc 0 T) : ∀ᵐ s ∂volume.restrict (Icc 0 t), p s :=
  ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hp

/-- An abstract form of the time comparison. The work can have either sign. -/
theorem trace_gronwall {H w : ℝ → ℝ} {A K d : ℝ} (ht : 0 ≤ t) (hK : 0 ≤ K)
    (hi : IntervalIntegrable w volume 0 t)
    (ha : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      H s ≤ A - (∫ r in (0 : ℝ)..s, w r) ∧ -w s ≤ K * (H s + d))
    (hb : H t ≤ A - (∫ r in (0 : ℝ)..t, w r)) :
    H t + d ≤ Real.exp (K * t) * (A + d) := by
  let u (s : ℝ) := A - (∫ r in (0 : ℝ)..s, w r) + d
  have hu : IntervalIntegrable u volume 0 t := by
    have hc := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
    rw [uIcc_of_le ht] at hc
    exact ((continuousOn_const.sub hc).add continuousOn_const).intervalIntegrable_of_Icc ht
  refine le_trans (b := u t) (by exact add_le_add_right hb _) (integral_gronwall ht hK hu ?_)
  intro s hs
  have hw : (∫ r in (0 : ℝ)..s, -w r) ≤ ∫ r in (0 : ℝ)..s, K * u r := by
    refine intervalIntegral.integral_mono_ae_restrict hs.1 (restrict_interval hi hs).neg
      ((restrict_interval hu hs).const_mul K) ?_
    filter_upwards [restrict_time ha hs] with r hr
    exact hr.2.trans (mul_le_mul_of_nonneg_left (add_le_add_right hr.1 d) hK)
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hw
  exact (show u s = (A + d) + -(∫ r in (0 : ℝ)..s, w r) by unfold u; ring).le.trans
    (add_le_add_left hw _)

variable {Y : Type*} [MeasurableSpace Y] {P : ℝ → Measure Y} {f g : ℝ → Y → ℝ}

/-- Time integral of the expectation under a time-dependent law. -/
def accumulated (P : ℝ → Measure Y) (f : ℝ → Y → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, ∫ y, f s y ∂P s

/-- The integrability needed for an iterated integral. The two measures
need not have finite mass. -/
structure PathIntegrable (P : ℝ → Measure Y) (f : ℝ → Y → ℝ) (T : ℝ) : Prop where
  space : ∀ᵐ s ∂volume.restrict (Icc 0 T), Integrable (f s) (P s)
  time : IntervalIntegrable (fun s => ∫ y, f s y ∂P s) volume 0 T

namespace PathIntegrable

theorem restrict (hf : PathIntegrable P f T) (ht : t ∈ Icc 0 T) :
    PathIntegrable P f t :=
  ⟨restrict_time hf.space ht, restrict_interval hf.time ht⟩

theorem zero (P : ℝ → Measure Y) (T : ℝ) : PathIntegrable P (fun _ _ => 0) T := by
  refine ⟨ae_of_all _ fun _ => integrable_zero _ _ _, ?_⟩
  simp

theorem scale (hf : PathIntegrable P f T) (c : ℝ) :
    PathIntegrable P (fun s y => c * f s y) T := by
  refine ⟨hf.space.mono fun _ hs => hs.const_mul c, ?_⟩
  simp only [integral_const_mul]
  exact hf.time.const_mul c

theorem mono (hf : PathIntegrable P f T) (hg : PathIntegrable P g T) (ht : t ∈ Icc 0 T)
    (h : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ᵐ y ∂P s, f s y ≤ g s y) :
    accumulated P f t ≤ accumulated P g t := by
  refine intervalIntegral.integral_mono_ae_restrict ht.1 (hf.restrict ht).time
    (hg.restrict ht).time ?_
  filter_upwards [restrict_time h ht, (hf.restrict ht).space, (hg.restrict ht).space]
    with s hs h1 h2
  exact integral_mono_ae h1 h2 hs

theorem monotone_time (hf : PathIntegrable P f T) (ht : t ∈ Icc 0 T)
    (h : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ᵐ y ∂P s, 0 ≤ f s y) :
    accumulated P f t ≤ accumulated P f T := by
  refine intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 ?_ hf.time
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self h] with s hs
  exact integral_nonneg_of_ae hs

theorem three_term {k : ℝ → Y → ℝ}
    (hf : PathIntegrable P f T) (hg : PathIntegrable P g T) (hk : PathIntegrable P k T)
    (ht : t ∈ Icc 0 T)
    (h : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ᵐ y ∂P s, -(f s y + g s y) ≤ k s y) :
    -(accumulated P f t + accumulated P g t) ≤ accumulated P k t := by
  unfold accumulated
  rw [← intervalIntegral.integral_add (hf.restrict ht).time (hg.restrict ht).time,
    ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_mono_ae_restrict ht.1
    (((hf.restrict ht).time.add (hg.restrict ht).time).neg) (hk.restrict ht).time ?_
  filter_upwards [restrict_time h ht, (hf.restrict ht).space, (hg.restrict ht).space,
    (hk.restrict ht).space] with s hs h1 h2 h3
  have he := integral_mono_ae (h1.add h2).neg h3 hs
  simpa only [Pi.neg_apply, Pi.add_apply, integral_neg, integral_add h1 h2] using he

end PathIntegrable

theorem accumulated_scale (P : ℝ → Measure Y) (f : ℝ → Y → ℝ) (c t : ℝ) :
    accumulated P (fun s y => c * f s y) t = c * accumulated P f t := by
  simp only [accumulated, integral_const_mul, intervalIntegral.integral_const_mul]

end
end JabinWang.JFA
