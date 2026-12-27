import JabinWang.TangentBalance
import JabinWang.ReferenceTimeEquation
import JabinWang.ChaoticReference

/-!
# From the time equation to relative entropy at every time
-/

namespace JabinWang
open MeasureTheory Set Filter Real
open scoped ENNReal Topology

namespace RelativeFlow

variable {d : ℕ} {T t c b : ℝ} {u v a g : ℝ → Cell d → ℝ}

private theorem average {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {p q : ℝ → X → ℝ} (ht : 0 ≤ T)
    (hp : ∀ t ∈ Icc 0 T, Integrable (p t) μ)
    (hq : Integrable (Function.uncurry q) ((volume.restrict (Icc 0 T)).prod μ))
    (hb : ∀ᵐ x ∂μ, IntegralBalance (fun t => p t x) (fun t => q t x) T) :
    IntegralBalance (fun t => ∫ x, p t x ∂μ) (fun t => ∫ x, q t x ∂μ) T := by
  have hi (s : ℝ) (hs : s ∈ Icc 0 T) :
      Integrable (Function.uncurry q) ((volume.restrict (Ioc 0 s)).prod μ) := by
    rw [Measure.restrict_prod_eq_prod_univ] at hq ⊢
    exact hq.mono_measure (Measure.restrict_mono
      (prod_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)) (Subset.refl _)) le_rfl)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
    (hi T (right_mem_Icc.mpr ht)).integral_prod_left, fun s hs => ?_⟩
  rw [← integral_sub (hp s hs) (hp 0 (left_mem_Icc.mpr ht)),
    intervalIntegral.integral_of_le hs.1, integral_integral_swap (hi s hs)]
  refine integral_congr_ae (hb.mono fun x hx => ?_)
  exact (hx.increment s hs).trans (intervalIntegral.integral_of_le hs.1)

theorem bounded (hu : TraceReference u T c) :
    ∃ C, ∀ s ∈ Icc 0 T, ∀ x, ‖u s x‖ ≤ C := by
  obtain ⟨C,hc⟩ := hu.logBound
  refine ⟨exp C, fun s hs x => ?_⟩
  rw [Real.norm_of_nonneg (hu.pos hs x).le, ← Real.log_le_iff_le_exp (hu.pos hs x)]
  exact (Real.le_norm_self _).trans (hc s hs x)

theorem paths (ht : 0 < T) (hu : TraceReference u T c) (he : ReferenceTimeEquation u a T)
    (ha : LocallyIntegrable (Function.uncurry a) ((volume.restrict (Icc 0 T)).prod volume)) :
    ∀ᵐ x ∂torusVolume d, IntegralBalance (fun t => u t x) (fun t => a t x) T := by
  have h := (he.balance ht hu.continuous (bounded hu) ha).paths ht hu.continuous (bounded hu) ha
  filter_upwards [ae_restrict_of_ae h] with x hx
  exact ⟨hx.1,fun t hst => sub_eq_iff_eq_add'.mpr (hx.2 t hst)⟩

noncomputable def entropy (p q : Cell d → ℝ) (x : Cell d) : ℝ :=
  p x * log (p x / q x) + q x - p x

noncomputable def rate (p q A B : Cell d → ℝ) (x : Cell d) : ℝ :=
  A x * log (p x / q x) + B x * (1 - p x / q x)

theorem entropy_integral {p q : Cell d → ℝ}
    (hp : LogDensity (torusVolume d) p) (hq : LogDensity (torusVolume d) q) :
    Integrable (entropy p q) (torusVolume d) ∧
    (∫ x, entropy p q x ∂torusVolume d) = (densityKL (torusVolume d) p q).toReal := by
  obtain ⟨hi,he⟩ := densityKL_formula (ae_of_all _ fun x => (hp.pos x).le)
    (ae_of_all _ hq.pos) hp.mass hq.mass
  have hh := hi.mp (hp.finite hq)
  have hu := integrable_of_integral_eq_one hp.mass
  have hv := integrable_of_integral_eq_one hq.mass
  refine ⟨(hh.add hv).sub hu,?_⟩
  unfold entropy
  rw [integral_sub (show Integrable (fun x => p x * log (p x / q x) + q x)
    (torusVolume d) from hh.add hv) hu, integral_add hh hv, hp.mass, hq.mass, add_sub_cancel_right, he]

private theorem right_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p q : X → ℝ} {C : ℝ} (hp : Integrable p μ) (hq : Measurable q)
    (hb : ∀ᵐ x ∂μ, ‖q x‖ ≤ C) : Integrable (fun x => p x * q x) μ := by
  simpa only [mul_comm] using hp.bdd_mul' hq.aestronglyMeasurable hb

theorem rate_integrable (hu : TraceReference u T c) (hv : TraceReference v T b)
    (ha : Integrable (Function.uncurry a) ((volume.restrict (Icc 0 T)).prod (torusVolume d)))
    (hg : Integrable (Function.uncurry g) ((volume.restrict (Icc 0 T)).prod (torusVolume d))) :
    Integrable (Function.uncurry fun s => rate (u s) (v s) (a s) (g s))
      ((volume.restrict (Icc 0 T)).prod (torusVolume d)) := by
  obtain ⟨C,hc⟩ := hu.logBound
  obtain ⟨D,hd⟩ := hv.logBound
  obtain ⟨M,hm⟩ := bounded hu
  have htime : ∀ᵐ z ∂(volume.restrict (Icc 0 T)).prod (torusVolume d), z.1 ∈ Icc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have hr := hu.joint.div hv.joint
  refine (right_mul (C := C + D) ha hr.log ?_).add
    (right_mul (C := 1 + M / b) hg (measurable_const (a := (1 : ℝ)) |>.sub hr) ?_)
  · filter_upwards [htime] with z hz
    dsimp only [Function.uncurry]
    rw [Real.log_div (hu.pos hz z.2).ne' (hv.pos hz z.2).ne']
    exact (norm_sub_le _ _).trans (add_le_add (hc _ hz _) (hd _ hz _))
  · filter_upwards [htime] with z hz
    refine (norm_sub_le _ _).trans (add_le_add (norm_one.le) ?_)
    dsimp only [Function.uncurry]
    rw [norm_div, Real.norm_of_nonneg (hv.pos hz z.2).le]
    exact div_le_div₀ ((norm_nonneg _).trans (hm _ hz z.2)) (hm _ hz z.2)
      hv.positive ((hv.density _ hz).1 _)

/-- The spatially integrated relative entropy has a primitive identity
on the closed interval, with both source terms present. -/
theorem balance (ht : 0 < T) (hu : TraceReference u T c) (hv : TraceReference v T b)
    (hu' : ReferenceTimeEquation u a T) (hv' : ReferenceTimeEquation v g T)
    (ha : Integrable (Function.uncurry a) ((volume.restrict (Icc 0 T)).prod (torusVolume d)))
    (hg : Integrable (Function.uncurry g) ((volume.restrict (Icc 0 T)).prod (torusVolume d)))
    (hal : LocallyIntegrable (Function.uncurry a) ((volume.restrict (Icc 0 T)).prod volume))
    (hgl : LocallyIntegrable (Function.uncurry g) ((volume.restrict (Icc 0 T)).prod volume)) :
    IntegralBalance (fun s => (densityKL (torusVolume d) (u s) (v s)).toReal)
      (fun s => ∫ x, rate (u s) (v s) (a s) (g s) x ∂torusVolume d) T := by
  have he (s) (hs : s ∈ Icc 0 T) := entropy_integral (hu.logDensity hs) (hv.logDensity hs)
  have h := average (p := fun s => entropy (u s) (v s)) ht.le (fun s hs => (he s hs).1)
    (rate_integrable hu hv ha hg) (by
      filter_upwards [paths ht hu hu' hal,paths ht hv hv' hgl] with x hx hy
      exact IntegralBalance.relative hx hy ht.le (fun s hs => hu.pos hs x)
        (fun s hs => hv.pos hs x))
  refine ⟨h.integrable,fun s hs => ?_⟩
  rw [← (he s hs).2, ← (he 0 (left_mem_Icc.mpr ht.le)).2]
  exact h.increment s hs

end RelativeFlow

end JabinWang
