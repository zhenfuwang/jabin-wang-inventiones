import JabinWang.InviscidCanonical
import JabinWang.ReflectedTime

/-!
# Extending the one-particle slope hypothesis in time

The input is a weak density gradient and a continuous score on each
good slice. Choosing an interior slice for the constant tails of the
reflection preserves the almost-everywhere slope condition on the
whole time axis.
-/

namespace JabinWang.Inviscid
open MeasureTheory FirstOrder Set

variable {d : ℕ} {p : ℝ × Cell d → ℝ} {r : ℝ → Cell d → ℝ}
  {B C c t M a q : ℝ}

def ScoredSlice (v : Cell d → ℝ) (M : ℝ) : Prop :=
  ∃ s, (∀ j, Continuous (s j)) ∧ TorusW11 v (fun j x => v x * s j x) ∧ SlopeGrowth (law v) s M

noncomputable abbrev selectedScore (p : ℝ × Cell d → ℝ) :=
  quotientGradient p (canonicalGrad (Function.curry p))

def ScoreMoment (p : ℝ × Cell d → ℝ) (M q : ℝ) : Prop :=
  (∀ j, Continuous (selectedScore p q j)) ∧
    SlopeGrowth (law (fun x => p (q,x))) (selectedScore p q) M

theorem ScoredSlice.identify {v : Cell d → ℝ} (h : ScoredSlice v M)
    (he : (fun x => p (q,x)) =ᵐ[volume] v) (hp : Continuous p) (hl : ∀ x, 0 < p (q,x)) :
    ScoreMoment p M q := by
  obtain ⟨s,hc,hw,hg⟩ := h
  have hr : Continuous (fun x => p (q,x)) := hp.comp (continuous_const.prodMk continuous_id)
  have hs : selectedScore p q = s := by
    funext j x
    have hu := (hw.weak j).weak_L1 hw.periodic hw.integrable (hw.periodic_grad j)
      (hw.integrable_grad j)
    have hi : canonicalGrad (Function.curry p) q j = fun y => p (q,y) * s j y :=
      canonicalGrad_eq (r := Function.curry p) (q := q) hr (hr.mul (hc j))
        (hu.congr he (he.mul (ae_eq_refl _)))
    rw [selectedScore, quotientGradient, hi, mul_div_cancel_left₀ _ (hl x).ne']
  have hm : law (fun x => p (q,x)) = law v :=
    withDensity_congr_ae (ae_restrict_of_ae (he.fun_comp ENNReal.ofReal))
  unfold ScoreMoment
  rw [hs, hm]
  exact ⟨hc,hg⟩

noncomputable def reflectDensity (p : ℝ × Cell d → ℝ) (t a : ℝ) (z : ℝ × Cell d) :=
  p (reflectedTime t a z.1, z.2)

theorem SelectedDensity.reflect (h : SelectedDensity r p t c B C) (ha : a ∈ Ioo 0 t) :
    SelectedDensity r (reflectDensity p t a) t c B C := by
  refine ⟨h.continuous.comp (((continuous_reflectedTime ha).comp continuous_fst).prodMk continuous_snd),
    fun q => h.periodic (reflectedTime t a q), fun z => h.lower (reflectedTime t a z.1, z.2),
    fun z => h.bounded (reflectedTime t a z.1, z.2), fun q => h.mass (reflectedTime t a q),
    fun q => h.spatial (reflectedTime t a q), ?_, ?_⟩
  · simpa only [reflectDensity, reflectedTime_eq (left_mem_Icc.mpr (ha.1.trans ha.2).le) a] using
      h.initial
  filter_upwards [h.agree, ae_restrict_mem measurableSet_Icc] with s hs hst
  simpa only [reflectDensity, reflectedTime_eq hst a] using hs

theorem SelectedDensity.slope_extension (h : SelectedDensity r p t c B C)
    (ht : 0 < t) (hc : 0 < c)
    (hs : ∀ᵐ u ∂volume.restrict (Icc 0 t), ScoredSlice (r u) M) :
    ∃ v, SelectedDensity r v t c B C ∧ ∀ᵐ u ∂volume, ScoreMoment v M u := by
  have hh : ∀ᵐ u ∂volume.restrict (Icc 0 t), ScoreMoment p M u := by
    filter_upwards [h.agree, hs] with u hu hv
    exact hv.identify hu h.continuous (fun x => hc.trans_le (h.lower _))
  obtain ⟨b,hb,hbt⟩ := (Measure.dense_of_ae (ae_imp_of_ae_restrict hh)).exists_mem_open
    isOpen_Ioo (nonempty_Ioo.mpr ht)
  exact ⟨_, h.reflect hbt, ae_reflectedTime hbt (hb (Ioo_subset_Icc_self hbt)) hh⟩

end JabinWang.Inviscid
