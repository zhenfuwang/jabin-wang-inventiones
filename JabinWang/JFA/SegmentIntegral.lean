import JabinWang.JFA.GradientEnergy
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Integration along almost every translated segment

Differentiate the integral over a sliding unit interval in two ways.
This gives a fundamental theorem for Lipschitz functions with an
almost everywhere prescribed derivative, without a smoothness assumption.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open scoped NNReal Topology

theorem segment_integral {f g : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (hg : Measurable g) (hd : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), HasDerivAt f (g t) t) :
    (∫ t in Icc (0 : ℝ) 1, g t) = f 1 - f 0 := by
  have hc := hf.continuous
  have ha := hasDerivAt_integral_of_dominated_loc_of_lip
    (F := fun s t => f (t+s)) (x₀ := (0 : ℝ)) (bound := fun _ => (L : ℝ))
    (μ := volume.restrict (Icc (0 : ℝ) 1)) one_pos
    (Eventually.of_forall fun s => (hc.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
    (by simpa using hc.integrableOn_Icc (a := (0 : ℝ)) (b := 1) (μ := volume))
    hg.aestronglyMeasurable
    (ae_of_all _ fun t => by
      rw [Real.nnabs_coe]
      exact (LipschitzWith.of_dist_le_mul (K := L) (f := fun s => f (t+s)) fun a b => by
        simpa using hf.dist_le_mul (t+a) (t+b)).lipschitzOnWith)
    (integrable_const _)
    (by
      filter_upwards [hd] with t ht
      have hh : HasDerivAt f (g t) (t+0) := by simpa using ht
      simpa [Function.comp_def] using hh.comp 0 ((hasDerivAt_id' (0 : ℝ)).const_add t))
  have hr (b : ℝ) := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 b) hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hb := (hr (1+0)).comp 0 ((hasDerivAt_id' (0 : ℝ)).const_add 1)
  have he : (fun s => ∫ t in Icc (0 : ℝ) 1, f (t+s)) =
      fun s => (∫ x in (0 : ℝ)..1+s, f x) - ∫ x in (0 : ℝ)..s, f x := by
    funext s
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_add_right,zero_add,eq_sub_iff_add_eq,add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)
  have h := ha.2
  rw [he] at h
  simpa using h.unique (hb.sub (hr 0))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {p : E → ℝ} {L : ℝ≥0}

theorem segment_difference (hp : LipschitzWith L p) (u : E) :
    ∀ᵐ z ∂μ, (∫ t in Icc (0 : ℝ) 1, fderiv ℝ p (z + t • u) u) = p (z+u) - p z := by
  have h : ∀ᵐ w ∂(volume.restrict (Icc (0 : ℝ) 1)).prod μ,
      DifferentiableAt ℝ p (w.2 + w.1 • u) := by
    apply (Measure.ae_prod_iff_ae_ae ((measurableSet_of_differentiableAt ℝ p).preimage
      (measurable_snd.add (measurable_fst.smul measurable_const)))).mpr
    exact ae_of_all _ fun t =>
      (measurePreserving_add_right μ (t • u)).quasiMeasurePreserving.ae hp.ae_differentiableAt
  filter_upwards [Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)] with z hz
  have hl : LipschitzWith ‖u‖₊ (fun t : ℝ => z + t • u) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [dist_add_left,dist_eq_norm,← sub_smul,norm_smul,mul_comm,dist_eq_norm]
    rfl
  have hd : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      HasDerivAt (fun s : ℝ => p (z+s • u)) (fderiv ℝ p (z+t • u) u) t := by
    filter_upwards [hz] with t ht
    have hu : HasDerivAt (fun s : ℝ => z+s • u) u t := by
      simpa using ((hasDerivAt_id' t).smul_const u).const_add z
    exact ht.hasFDerivAt.comp_hasDerivAt t hu
  simpa [Function.comp_def] using segment_integral (hp.comp hl)
    ((continuous_fst.clm_apply continuous_snd).measurable.comp
      (((measurable_fderiv ℝ p).comp hl.continuous.measurable).prodMk (measurable_const (a := u)))) hd


end
end JabinWang.JFA.Split
