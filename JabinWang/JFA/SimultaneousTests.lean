import JabinWang.JFA.SliceTests
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# A common exceptional set for all weak derivative tests

On each closed ball the restrictions of a test and its directional
derivative form a point of a separable metric space. We intersect
the sets of full measure for a countable dense subfamily, then use
continuity of both integrals in the uniform norm.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open TopologicalSpace Metric
open scoped Topology ContDiff

private theorem continuous_observe {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {m : Measure K} {p : K → ℝ} (hp : Integrable p m) :
    Continuous (fun φ : C(K, ℝ) => ∫ x, p x * φ x ∂m) := by
  refine continuous_iff_continuousAt.mpr fun φ => ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖p x‖ * (‖φ‖ + 1))
    (Eventually.of_forall fun ψ => hp.aestronglyMeasurable.mul ψ.continuous.aestronglyMeasurable)
    ?_ (hp.norm.mul_const _) ?_
  · filter_upwards [continuous_norm.continuousAt.eventually
      (gt_mem_nhds (lt_add_one ‖φ‖))] with ψ hψ
    exact ae_of_all _ fun x => (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left ((ψ.norm_coe_le_norm x).trans hψ.le) (norm_nonneg _))
  · exact ae_of_all _ fun x => ((continuous_eval_const x).tendsto φ).const_mul (p x)

variable {Y I : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y] [MeasurableSpace I]
    {m : Measure Y} {μ : Measure I} {p w : I → Y → ℝ} {a : Y}

private theorem on_ball (hi : ∀ᵐ t ∂μ, Integrable (p t) m ∧ Integrable (w t) m)
    (h : ∀ φ : Y → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∀ᵐ t ∂μ, (∫ y, p t y * fderiv ℝ φ y a ∂m) = -∫ y, w t y * φ y ∂m)
    (n : ℕ) :
    ∀ᵐ t ∂μ, ∀ φ : Y → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ closedBall (0:Y) n →
      (∫ y, p t y * fderiv ℝ φ y a ∂m) = -∫ y, w t y * φ y ∂m := by
  let K := closedBall (0:Y) n
  have hk : MeasurableSet K := measurableSet_closedBall
  letI : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let ν := m.comap (Subtype.val : K → Y)
  let D := {φ : Y → ℝ // ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ K}
  let R : D → C(K,ℝ) × C(K,ℝ) := fun φ =>
    (⟨fun x => fderiv ℝ φ.val x.val a,
      ((φ.property.1.continuous_fderiv (by simp)).clm_apply continuous_const).comp
        continuous_subtype_val⟩,
      ⟨fun x => φ.val x.val,φ.property.1.continuous.comp continuous_subtype_val⟩)
  let F := fun t (r : range R) => ∫ x : K, p t x * r.val.1 x ∂ν
  let G := fun t (r : range R) => -(∫ x : K, w t x * r.val.2 x ∂ν)
  have hf (t) (φ : D) : F t ⟨R φ,mem_range_self φ⟩ =
      ∫ y, p t y * fderiv ℝ φ.val y a ∂m := by
    refine (integral_subtype_comap hk (fun y => p t y * fderiv ℝ φ.val y a) (μ := m)).trans ?_
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    rw [fderiv_of_notMem_tsupport ℝ (fun h => hy (φ.property.2.2 h)),
      ContinuousLinearMap.zero_apply,mul_zero]
  have hg (t) (φ : D) : G t ⟨R φ,mem_range_self φ⟩ = -∫ y, w t y * φ.val y ∂m := by
    refine congrArg Neg.neg ((integral_subtype_comap hk (fun y => w t y * φ.val y) (μ := m)).trans ?_)
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    rw [image_eq_zero_of_notMem_tsupport (fun h => hy (φ.property.2.2 h)),mul_zero]
  obtain ⟨S,hS,hd⟩ := exists_countable_dense (range R)
  have he : ∀ᵐ t ∂μ, ∀ r ∈ S, F t r = G t r := by
    refine (ae_ball_iff hS).mpr fun r _ => ?_
    obtain ⟨_,φ,rfl⟩ := r
    filter_upwards [h φ.val φ.property.1 φ.property.2.1] with t ht
    exact (hf t φ).trans (ht.trans (hg t φ).symm)
  filter_upwards [hi,he] with t ht htest
  have hF : Continuous (F t) :=
    (continuous_observe ((integrableOn_iff_comap_subtypeVal hk).mp ht.1.integrableOn)).comp
      (continuous_fst.comp continuous_subtype_val)
  have hG : Continuous (G t) :=
    ((continuous_observe ((integrableOn_iff_comap_subtypeVal hk).mp ht.2.integrableOn)).comp
      (continuous_snd.comp continuous_subtype_val)).neg
  have hall (r) : F t r = G t r :=
    closure_minimal (fun x hx => htest x hx) (isClosed_eq hF hG) (hd r)
  intro φ hφ hc hs
  let u : D := ⟨φ,hφ,hc,hs⟩
  exact (hf t u).symm.trans ((hall _).trans (hg t u))

theorem simultaneous_partial (hi : ∀ᵐ t ∂μ, Integrable (p t) m ∧ Integrable (w t) m)
    (h : ∀ φ : Y → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∀ᵐ t ∂μ, (∫ y, p t y * fderiv ℝ φ y a ∂m) = -∫ y, w t y * φ y ∂m) :
    ∀ᵐ t ∂μ, WeakPartial m (p t) (w t) a := by
  filter_upwards [ae_all_iff.mpr (on_ball hi h)] with t ht
  intro φ hd hs
  obtain ⟨r,hr⟩ := hs.isCompact.isBounded.subset_closedBall 0
  exact ht ⌈r⌉₊ φ hd hs (hr.trans (closedBall_subset_closedBall (Nat.le_ceil _)))

end
end JabinWang.JFA.Split
