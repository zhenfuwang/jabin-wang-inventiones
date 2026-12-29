import JabinWang.JFA.GradientEnergy
import JabinWang.JFA.LipschitzTrace

/-!
# Integration along almost every translated segment

Apply the Lipschitz trace identity to the restriction of the profile
to almost every translated line segment.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open scoped NNReal Topology

theorem segment_integral {f g : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (hd : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), HasDerivAt f (g t) t) :
    (∫ t in Icc (0 : ℝ) 1, g t) = f 1 - f 0 := by
  exact (lipschitz_trace hf zero_le_one hd).2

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
  simpa [Function.comp_def] using segment_integral (hp.comp hl) hd

end
end JabinWang.JFA.Split
