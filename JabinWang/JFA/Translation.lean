import JabinWang.JFA.ClosedKL
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Translation estimates in L¹

Integrating a weak directional derivative against translated tests
gives a quantitative estimate for a finite displacement. We recover
the L¹ norm from compact smooth tests by approximating the sign.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ContDiff Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {m : Measure E} {q g ψ : E → ℝ} {h : E} {C : ℝ}

def Translation (m : Measure E) (q : E → ℝ) (C : ℝ) : Prop :=
  ∀ h : E, (∫ z, ‖q (z-h) - q z‖ ∂m) ≤ C * ‖h‖

def TestVariation (m : Measure E) (q : E → ℝ) (h : E) (C : ℝ) : Prop :=
  ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∀ z, |ψ z| ≤ 1) →
    ‖(∫ z, q z * ψ (z+h) ∂m) - ∫ z, q z * ψ z ∂m‖ ≤ C

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
private theorem pair_integrable (hq : Integrable q m) (hc : Continuous ψ)
    (hb : ∀ z, |ψ z| ≤ 1) : Integrable (fun z => q z * ψ z) m := by
  simpa only [mul_comm] using hq.bdd_mul hc.aestronglyMeasurable
    ⟨1,fun z => by simpa only [Real.norm_eq_abs] using hb z⟩

omit [FiniteDimensional ℝ E] in
theorem variation_of_weakPartial (hq : Integrable q m) (hg : Integrable g m)
    (hw : WeakPartial m q g h) : TestVariation m q h (∫ z, ‖g z‖ ∂m) := by
  intro ψ hd hs hb
  let F := fun t : ℝ => ∫ z, q z * ψ (z+t • h) ∂m
  let G := fun t : ℝ => ∫ z, q z * fderiv ℝ ψ (z+t • h) h ∂m
  have hc := hd.continuous_fderiv (by simp)
  obtain ⟨D,hD⟩ := (hs.fderiv ℝ).exists_bound_of_continuous hc
  have hdiff (t : ℝ) : HasDerivAt F (G t) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := m)
      (F := fun s z => q z * ψ (z+s • h))
      (F' := fun s z => q z * fderiv ℝ ψ (z+s • h) h)
      zero_lt_one ?_ (pair_integrable hq (hd.continuous.comp
        (continuous_id.add continuous_const)) (fun _ => hb _)) ?_ ?_
      (hq.norm.mul_const (D * ‖h‖)) ?_).2
    · exact Eventually.of_forall fun s => hq.1.mul
        (hd.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
    · exact hq.1.mul (((hc.comp (continuous_id.add continuous_const)).clm_apply
        continuous_const).aestronglyMeasurable)
    · refine ae_of_all _ fun z s _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hD _) (norm_nonneg _))) (norm_nonneg _)
    · refine ae_of_all _ fun z s _ => ?_
      have hline : HasDerivAt (fun u : ℝ => z + u • h) h s := by
        simpa using ((hasDerivAt_id' s).smul_const h).const_add z
      exact ((hd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
        hline).const_mul (q z)
  have hbound (t : ℝ) : ‖G t‖ ≤ ∫ z, ‖g z‖ ∂m := by
    have he (z : E) :
        fderiv ℝ (fun x => ψ (x+t • h)) z h = fderiv ℝ ψ (z+t • h) h := by
      have hlin := (hasFDerivAt_id (𝕜 := ℝ) z).add_const (t • h)
      exact congrArg (fun A : E →L[ℝ] ℝ => A h)
        (((hd.differentiable (by simp) _).hasFDerivAt.comp z hlin).fderiv)
    have hshift := hw (fun x => ψ (x+t • h))
      (hd.comp (contDiff_id.add contDiff_const)) (hs.comp_homeomorph (Homeomorph.addRight _))
    simp only [he] at hshift
    unfold G
    rw [hshift,norm_neg]
    refine norm_integral_le_of_norm_le hg.norm (ae_of_all _ fun z => ?_)
    rw [norm_mul,Real.norm_eq_abs (ψ _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb _)
  have ht := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := 1)
    (fun t _ => (hdiff t).hasDerivWithinAt) (fun t _ => hbound t) 1 (by simp)
  simpa only [F,one_smul,zero_smul,add_zero,sub_zero,mul_one] using ht

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem TestVariation.add {k : E} {D : ℝ}
    (hh : TestVariation m q h C) (hk : TestVariation m q k D) :
    TestVariation m q (h+k) (C+D) := by
  intro ψ hd hs hu
  have ht := hh (fun z => ψ (z+k)) (hd.comp (contDiff_id.add contDiff_const))
    (hs.comp_homeomorph (Homeomorph.addRight _)) (fun _ => hu _)
  simp only [add_assoc] at ht
  exact (norm_sub_le_norm_sub_add_norm_sub _ (∫ z, q z * ψ (z+k) ∂m) _).trans
    (add_le_add ht (hk ψ hd hs hu))

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem TestVariation.mono {D : ℝ} (hh : TestVariation m q h C) (hcd : C ≤ D) :
    TestVariation m q h D := fun _ hd hs hu => (hh _ hd hs hu).trans hcd

variable [m.IsAddHaarMeasure]

theorem l1_of_smooth_tests (hg : Measurable g) (hi : Integrable g m)
    (ht : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∀ z, |ψ z| ≤ 1) →
      ‖∫ z, g z * ψ z ∂m‖ ≤ C) : (∫ z, ‖g z‖ ∂m) ≤ C := by
  let φ : E → ℝ := fun z => if 0 ≤ g z then 1 else -1
  have hm : Measurable φ := Measurable.ite (measurableSet_le measurable_const hg)
    measurable_const measurable_const
  have hb (z : E) : |φ z| ≤ 1 := by unfold φ; split <;> simp
  obtain ⟨ψ,hd,hu,hl⟩ := compact_approximation (ν := m) hm hb
  have hlim : Tendsto (fun n => ∫ z, g z * ψ n z ∂m) atTop
      (𝓝 (∫ z, ‖g z‖ ∂m)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖g z‖)
      (fun n => hi.1.mul (hd n).1.continuous.aestronglyMeasurable) hi.norm ?_ ?_
    · refine fun n => ae_of_all _ fun z => ?_
      rw [norm_mul,Real.norm_eq_abs (ψ _ _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (hu _ _)
    · filter_upwards [hl] with z hz
      have he : g z * φ z = ‖g z‖ := by
        rw [Real.norm_eq_abs]
        unfold φ
        split
        · rename_i hh; rw [abs_of_nonneg hh,mul_one]
        · rename_i hh; rw [abs_of_neg (lt_of_not_ge hh),mul_neg_one]
      rw [← he]
      exact tendsto_const_nhds.mul hz
  exact le_of_tendsto hlim (Eventually.of_forall fun n =>
    (le_abs_self _).trans (ht _ (hd n).1 (hd n).2 (hu n)))

theorem translation_of_testVariation (hq : Measurable q) (hi : Integrable q m)
    (ht : ∀ h, TestVariation m q h (C * ‖h‖)) : Translation m q C := by
  intro h
  have hi' : Integrable (fun z => q (z-h)) m := (measurePreserving_sub_right m h).integrable_comp_of_integrable hi
  refine l1_of_smooth_tests ((hq.comp (measurable_id.sub measurable_const)).sub hq)
    (hi'.sub hi) ?_
  intro ψ hd hs hb
  have he : (∫ z, q (z-h) * ψ z ∂m) = ∫ z, q z * ψ (z+h) ∂m := by
    simpa only [sub_add_cancel] using
      integral_sub_right_eq_self (μ := m) (fun z => q z * ψ (z+h)) h
  simp only [sub_mul]
  rw [integral_sub (pair_integrable hi' hd.continuous hb)
    (pair_integrable hi hd.continuous hb),he]
  exact ht h ψ hd hs hb

end
end JabinWang.JFA
