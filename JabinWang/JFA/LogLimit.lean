import JabinWang.JFA.EntropyTrace
import JabinWang.EntropyDual

/-!
# Removing a positive floor from a logarithmic test

The regularized references need not be probability densities. This matters
on an infinite volume phase space. A uniform upper bound on the regularized
entropy implies absolute continuity at the limit, even in the presence of
vacuum. No logarithmic integrability of the limiting reference under the
weak law is assumed here.
-/

namespace JabinWang.JFA

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

variable {Y : Type*} [MeasurableSpace Y] {m P : Measure Y} {p q : Y → ℝ}
  {R : ℕ → Y → ℝ} {B C : ℝ}

/-- Log tests with a positive lower bound that may deteriorate as n grows. -/
structure Floors (q : Y → ℝ) (R : ℕ → Y → ℝ) (B : ℝ) : Prop where
  measurable : ∀ n, Measurable (R n)
  lower : ∀ n, ∃ c > 0, ∀ y, c ≤ R n y
  upper : ∀ n y, R n y ≤ B
  majorize : ∀ n y, q y ≤ R n y
  limit : ∀ y, Tendsto (fun n => R n y) atTop (𝓝 (q y))

theorem LogPair.positive (h : LogPair m p q) :
    ∀ᵐ y ∂lawOfDensity m p, 0 < q y := by
  apply (ae_withDensity_iff h.left.measurable.ennreal_ofReal).mpr
  filter_upwards [h.support] with y hy hp
  exact (h.right.nonneg y).lt_of_ne (fun he => hp (by simp [hy he.symm]))

namespace Floors

variable (h : Floors q R B)
include h

theorem pos (n : ℕ) (y : Y) : 0 < R n y := by
  obtain ⟨_,hc,hle⟩ := h.lower n
  exact hc.trans_le (hle y)

theorem logs [IsFiniteMeasure P] (n : ℕ) :
    Integrable (fun y => Real.log (R n y)) P := by
  obtain ⟨c,hc,hle⟩ := h.lower n
  refine (integrable_const (max |Real.log c| |Real.log B|)).mono'
    (h.measurable n).log.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  exact abs_le_max_abs_abs (Real.log_le_log hc (hle y))
    (Real.log_le_log (h.pos n y) (h.upper n y))

theorem mean_le (hp : LogPair m p q) (n : ℕ) :
    logMean m p q ≤ logMean m p (R n) := by
  haveI := hp.left.probability
  exact integral_mono_ae hp.cross (h.logs n)
    (hp.positive.mono fun y hy => Real.log_le_log hy (h.majorize n y))

theorem mean_limit (hp : LogPair m p q) :
    Tendsto (fun n => logMean m p (R n)) atTop (𝓝 (logMean m p q)) := by
  haveI := hp.left.probability
  refine tendsto_integral_of_dominated_convergence
    (fun y => |Real.log (q y)| + |Real.log B|)
    (fun n => (h.measurable n).log.aestronglyMeasurable)
    (hp.cross.abs.add (integrable_const _)) ?_ ?_
  · intro n
    exact hp.positive.mono fun y hy => (abs_le_max_abs_abs
      (Real.log_le_log hy (h.majorize n y)) (Real.log_le_log (h.pos n y) (h.upper n y))).trans
      (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))
  · exact hp.positive.mono fun y hy =>
      (Real.continuousAt_log hy.ne').tendsto.comp (h.limit y)

/-- Bounded integrals of the log deficits preclude positive mass on vacuum. -/
theorem positive_ae [IsFiniteMeasure P] (hq : ∀ y, 0 ≤ q y)
    (hb : ∀ n, (∫ y, Real.log B - Real.log (R n y) ∂P) ≤ C) :
    ∀ᵐ y ∂P, 0 < q y := by
  let L (n : ℕ) (y : Y) := ENNReal.ofReal (Real.log B - Real.log (R n y))
  have hm (n : ℕ) : Measurable (L n) :=
    (measurable_const.sub (h.measurable n).log).ennreal_ofReal
  have hlim : (∫⁻ y, liminf (fun n => L n y) atTop ∂P) ≤ ENNReal.ofReal C := by
    refine (lintegral_liminf_le' (fun n => (hm n).aemeasurable)).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall fun n => ?_).frequently)
    have hi : Integrable (fun y => Real.log B - Real.log (R n y)) P :=
      (integrable_const (Real.log B)).sub (h.logs (P := P) n)
    have hn : ∀ᵐ y ∂P, 0 ≤ Real.log B - Real.log (R n y) :=
      ae_of_all _ fun y => sub_nonneg.mpr (Real.log_le_log (h.pos n y) (h.upper n y))
    unfold L
    rw [← ofReal_integral_eq_lintegral_ofReal hi hn]
    exact ENNReal.ofReal_le_ofReal (hb n)
  filter_upwards [ae_lt_top (Measurable.liminf hm) (hlim.trans_lt ENNReal.ofReal_lt_top).ne]
    with y hy
  apply (hq y).lt_of_ne
  intro hz
  have h0 : Tendsto (fun n => R n y) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz.symm ▸ h.limit y, Eventually.of_forall fun n => h.pos n y⟩
  have ht := Real.tendsto_log_nhdsGT_zero.comp h0
  have ht' : Tendsto (fun n => Real.log B - Real.log (R n y)) atTop atTop :=
    by simpa only [sub_eq_add_neg, Function.comp_def] using
      tendsto_atTop_add_const_left atTop (Real.log B) (tendsto_neg_atBot_atTop.comp ht)
  exact hy.ne (ENNReal.tendsto_ofReal_atTop.comp ht').liminf_eq

/-- Recovery of support and integrability, followed by the upper bound
for the actual KL divergence. -/
theorem recover (hp : Density m p) (hq : Density m q)
    (hi : Integrable (fun y => Real.log (p y)) (lawOfDensity m p))
    (hb : ∀ n, logMean m p p - logMean m p (R n) ≤ C) :
    LogPair m p q ∧ (densityKL m p q).toReal ≤ C := by
  haveI := hp.probability
  have hd (n : ℕ) :
      (∫ y, Real.log B - Real.log (R n y) ∂lawOfDensity m p) ≤
        Real.log B + C - logMean m p p := by
    rw [integral_sub (integrable_const _) (h.logs n), integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    have hbn := hb n
    unfold logMean at hbn ⊢
    linarith only [hbn]
  have hpos := h.positive_ae hq.nonneg hd
  have hs : ∀ᵐ y ∂m, q y = 0 → p y = 0 := by
    filter_upwards [(ae_withDensity_iff hp.measurable.ennreal_ofReal).mp hpos] with y hy hq0
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp (by_contra fun hn =>
      (hy hn).ne' hq0)) (hp.nonneg _)
  have hd' := fatou_bound
    (F := fun n y => Real.log B - Real.log (R n y))
    (fun n => (integrable_const _).sub (h.logs n))
    (fun n => ae_of_all _ fun y => sub_nonneg.mpr (Real.log_le_log (h.pos n y) (h.upper n y)))
    (measurable_const.sub hq.measurable.log)
    (hpos.mono fun y hy => tendsto_const_nhds.sub
      ((Real.continuousAt_log hy.ne').tendsto.comp (h.limit y))) hd
  have hc : Integrable (fun y => Real.log (q y)) (lawOfDensity m p) := by
    refine ((integrable_const (Real.log B)).sub hd'.1).congr (ae_of_all _ fun y => ?_)
    simp only [Pi.sub_apply, sub_sub_cancel]
  have hpair : LogPair m p q := ⟨hp,hq,hs,hi,hc⟩
  refine ⟨hpair, ?_⟩
  rw [hpair.entropy_eq]
  exact le_of_tendsto' (tendsto_const_nhds.sub (h.mean_limit hpair)) hb

end Floors
end
end JabinWang.JFA
