import JabinWang.SobolevReference
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Recovery of the terminal reference density

Changing the density to zero and assigning arbitrary spatial fields at the
terminal time does not affect the Sobolev hypotheses or the weak time
equation. The continuous representative recovers the unit density pointwise.
-/

namespace JabinWang.Checks
open MeasureTheory Set

variable {d : ℕ}

private theorem weak_one (v : Cell d) :
    WeakPartial volume (fun _ => 1) (fun _ => 0) v := by
  intro ψ hψ hs
  have hdψ : Continuous (fun x => fderiv ℝ ψ x v) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun _ => (1 : ℝ)) (g := ψ) (v := v) (μ := volume)
    (by simp)
    (by simpa using hdψ.integrable_of_hasCompactSupport (μ := volume) (hs.fderiv_apply ℝ v))
    (by simpa using hψ.continuous.integrable_of_hasCompactSupport (μ := volume) hs)
    (differentiable_const _) (hψ.differentiable (by simp))
  simpa using h

private theorem unit_sobolev :
    SpatialSobolev (fun _ : Cell d => 1) ⟨0, 0, 0, 0⟩ 1 := by
  have hz : CellLp (fun _ : Cell d => 0) 1 :=
    ⟨measurable_const, fun _ _ => rfl, memLp_const _, by simp⟩
  refine ⟨⟨measurable_const, fun _ _ => rfl, memLp_const _, ?_⟩, fun _ => hz, fun _ => hz,
    fun _ => weak_one _, by simp [WeakPartial]⟩
  rw [eLpNorm_const' _ (by simp) (by simp)]
  simp

example {T : ℝ} (ht : 0 < T) (D : InteractionFields (Cell d) d) :
    let r := fun s (_ : Cell d) => if s = T then (0 : ℝ) else 1
    let P := fun s => if s = T then D else ⟨0, 0, 0, 0⟩
    let R : ReferenceEquation (Cell d) ℝ := ⟨0, 0, 0, 0, 0⟩
    (∀ x, r T x = 0) ∧ SobolevSlab r P T 1 1 ∧ ReferenceTimeEquation r R.dt T ∧
      ∃ v Q, SobolevReference r v P Q R T 1 1 ∧ ∀ x, v T x = 1 := by
  intro r P R
  have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ T := by simp [ae_iff]
  have hne' : ∀ᵐ s ∂volume.restrict (Icc 0 T), s ≠ T := ae_restrict_of_ae hne
  have hu {s} (hs : s ≠ T) : r s = fun _ => 1 := funext fun _ => if_neg hs
  have hslab : SobolevSlab r P T 1 1 := by
    refine ⟨Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      measurable_const measurable_const, ?_, ?_, ?_⟩
    · filter_upwards [hne'] with s hs
      rw [hu hs, show P s = ⟨0, 0, 0, 0⟩ from if_neg hs]
      exact unit_sobolev
    · filter_upwards [hne'] with s hs
      rw [hu hs]
      exact ae_of_all _ fun _ => le_rfl
    · filter_upwards [hne'] with s hs
      rw [hu hs, integral_const, measureReal_univ_eq_one, one_smul]
  have hw : ReferenceTimeEquation r R.dt T := by
    intro ψ _ _ η _ _
    simp only [R, Pi.zero_apply, zero_mul, integral_zero, intervalIntegral.integral_zero, neg_zero]
    apply intervalIntegral.integral_zero_ae
    filter_upwards [hne] with s hs
    simp only [hu hs, hu ht.ne, sub_self, zero_mul, implies_true]
  refine ⟨by simp [r], hslab, hw, ?_⟩
  have hi : LocallyIntegrable (r 0) volume := by
    rw [hu ht.ne]
    exact continuous_const.locallyIntegrable
  obtain ⟨v, Q, hv⟩ := hslab.representative (R := R) ht zero_le_one hw
    measurable_const hi continuous_const.locallyIntegrable
  refine ⟨v, Q, hv, fun x => ?_⟩
  have hc : ContinuousOn (fun s => v s x) (Icc 0 T) :=
    hv.slab.continuous.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hs => ⟨hs, trivial⟩)
  refine Measure.eqOn_Icc_of_ae_eq volume ht.ne ?_ hc continuousOn_const (right_mem_Icc.mpr ht.le)
  filter_upwards [hv.agree, hne', ae_restrict_mem measurableSet_Icc] with s hs hst hmem
  have hcs : Continuous (v s) := hv.slab.continuous.comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ => ⟨hmem, trivial⟩)
  rw [hu hst] at hs
  exact congrFun (Measure.eq_of_ae_eq hs hcs continuous_const) x

end JabinWang.Checks
