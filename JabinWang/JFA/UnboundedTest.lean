import JabinWang.JFA.CutoffIntegral
import JabinWang.SmoothClip
import JabinWang.EntropyDual

/-!
# Testing a continuity equation with an unbounded nonnegative observable

The only estimate needed on the derivative is along the actual flow.
Smooth bounded truncations and Fatou's lemma recover both integrability
and a quantitative estimate at the chosen time.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ContDiff Topology
noncomputable section

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y]
  {m : Measure Y} [SigmaFinite m] {p : ℝ → Y → ℝ} {T t : ℝ}
  {A : ℝ × Y → ℝ × Y} {φ g : ℝ × Y → ℝ}

omit [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y] in
theorem clipped_derivative (hd : ContDiff ℝ ∞ φ) (n : ℕ) (w v : ℝ × Y) :
    ‖fderiv ℝ (smoothClip n ∘ φ) w v‖ ≤ ‖fderiv ℝ φ w v‖ := by
  have h := (smoothClip_deriv n (φ w)).comp_hasFDerivAt w
    (hd.differentiable (by simp) w).hasFDerivAt
  rw [h.fderiv, ContinuousLinearMap.smul_apply, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (clipSlope_bound _ _)

theorem WeakRule.propagate {B : Boundary Y} (h : WeakRule m p T A (fun _ => 0) 1 B) (hp : DensityPath m p T)
    (hm : Measurable A) (ht : t ∈ Icc 0 T) (hd : ContDiff ℝ ∞ φ) (hF : B.Glued φ)
    (hn : ∀ w, 0 ≤ φ w)
    (hi : Integrable (fun z => φ (0,z)) (laws m p 0)) (hg : Integrable g (flow m p t))
    (hb : ∀ᵐ w ∂flow m p t, ‖fderiv ℝ φ w (A w)‖ ≤ g w) :
    Integrable (fun z => φ (t,z)) (laws m p t) ∧
      pairing m p φ t ≤ pairing m p φ 0 + ∫ w, g w ∂flow m p t := by
  let ψ (n : ℕ) := smoothClip n ∘ φ
  have hψ n : ContDiff ℝ ∞ (ψ n) := (smoothClip_smooth n).comp hd
  have hu (n : ℕ) (w : ℝ × Y) : ‖ψ n w‖ ≤ (n:ℝ) + 1 := smoothClip_bound n (φ w)
  have hj (n : ℕ) (s) (hs : s ∈ Icc 0 T) : Integrable (fun y => ψ n (s,y)) (laws m p s) := by
    haveI : IsProbabilityMeasure (laws m p s) := (hp.density s hs).probability
    exact Integrable.of_bound ((hψ n).continuous.measurable.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable _ (ae_of_all _ fun y => hu n (s,y))
  refine fatou_bound (F := fun n z => ψ n (t,z)) (fun n => hj n t ht)
    (fun n => ae_of_all _ fun y => ?_)
    (hd.continuous.measurable.comp (measurable_const.prodMk measurable_id))
    (ae_of_all _ fun y => tendsto_smoothClip (φ (t,y))) ?_
  · change 0 ≤ smoothClip n (φ (t,y))
    exact div_nonneg (hn _) (by positivity)
  · intro n
    have h0 : pairing m p (ψ n) 0 ≤ pairing m p φ 0 := by
      refine integral_mono (hj n 0 (left_mem_Icc.mpr (ht.1.trans ht.2))) hi fun z => ?_
      exact (le_abs_self _).trans ((smoothClip_le n _).trans_eq (abs_of_nonneg (hn _)))
    have hm' : Measurable (weakOp A (fun _ => 0) (ψ n)) := by
      unfold weakOp
      simp only [zero_mul,add_zero]
      have hc : Continuous (fun p : ((ℝ × Y) →L[ℝ] ℝ) × (ℝ × Y) => p.1 p.2) :=
        continuous_fst.clm_apply continuous_snd
      exact hc.measurable.comp (((hψ n).continuous_fderiv (by simp)).measurable.prodMk hm)
    have hb' : ∀ᵐ w ∂flow m p t, ‖weakOp A (fun _ => 0) (ψ n) w‖ ≤ g w := by
      filter_upwards [hb] with w hw
      simp only [weakOp,zero_mul,add_zero]
      exact (clipped_derivative hd n w (A w)).trans hw
    have hI := hg.mono' hm'.aestronglyMeasurable hb'
    have he := (h.exhaust B B.cutoff_glued (hF.comp (smoothClip n)) hp ht (hψ n)
      (fun _ _ _ => hu n _) hm).eq hI
    rw [one_mul,sub_eq_iff_eq_add'] at he
    exact he.le.trans (add_le_add h0
      (integral_mono_ae hI hg (hb'.mono fun _ hh => (le_abs_self _).trans hh)))

end
end JabinWang.JFA
