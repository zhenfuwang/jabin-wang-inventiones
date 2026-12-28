import JabinWang.CurvatureEnvelope

/-!
# Cancellation of the Hessian and the bounded divergence under the reference law
-/

namespace JabinWang

open MeasureTheory Filter FirstOrder
open Finset
open scoped RealInnerProductSpace ENNReal Topology

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {u w : Fin N → ℝ × (Fin N → Cell d) → E}
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {i l : Fin N}
  {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ}
  {U L : Fin d → Cell d → ℝ} {K B G c M β s T : ℝ}
  {b ψ r : Cell d → ℝ} {g : Fin d → Cell d → ℝ}
  {D : InteractionFields (Cell d) d} {f : Cell d → ℝ} {A : ℝ}
  {μ : Measure (ℝ × (Fin N → Cell d))} [IsProbabilityMeasure μ]

namespace FirstOrder.Slice

theorem curvature_zero (h : Slice D r c G) (hw : DiagonalPotential κ W K)
    (hd : DiagonalDensity (kernelDiv κ) (fun _ => f) B) (y : Cell d) :
    (∫ x, curvaturePair D r W f x y ∂law r) = 0 := by
  have hs := h.spatial.choose_spec
  have hi (k) (_ : k ∈ univ) : Integrable
      (fun x => translatedMatrix W k x y * D.hess k x) (torusVolume d) :=
    (hs.hess k).first.1.mul_of_top_right (memLp_top_of_bound
      (translatedMatrix_measurable hw.measurable k).of_uncurry_right.aestronglyMeasurable
      K (ae_of_all _ fun x => translatedMatrix_bound hw.entry k x y))
  have hf : Integrable (fun x => f (x-y) * r x) (torusVolume d) :=
    hs.density.first.1.mul_of_top_right (memLp_top_of_bound ((hd.density ()).measurable.comp
      (measurable_id.sub measurable_const)).aestronglyMeasurable B
        (ae_of_all _ fun _ => hd.entry () _))
  rw [h.change_law]
  have he (x) : r x * curvaturePair D r W f x y =
      (∑ k, translatedMatrix W k x y * D.hess k x) - f (x-y) * r x := by
    unfold curvaturePair ratio
    rw [mul_sub,Finset.mul_sum,mul_comm (r x) (f _)]
    refine congrArg (· - f (x-y) * r x) (sum_congr rfl fun k _ => ?_)
    rw [mul_left_comm,mul_div_cancel₀ _ (h.pos x).ne']
  simp_rw [he]
  rw [integral_sub (integrable_finset_sum univ hi) hf,hw.hessian_column hd hs,sub_self]

theorem curvature_cancellation (h : Slice D r c G)
    (hg : LpGrowth (torusVolume d) (hessianLength D.hess) A) (hw : DiagonalPotential κ W K)
    (hd : DiagonalDensity (kernelDiv κ) (fun _ => f) B) :
    ColumnCancellation (law r) (curvaturePair D r W f) := by
  haveI := h.probability
  have hm : Measurable (Function.uncurry (curvaturePair D r W f)) := by
    apply Measurable.sub
    · exact Finset.measurable_sum _ fun k _ =>
        (translatedMatrix_measurable hw.measurable k).mul ((h.ratio_meas k).comp measurable_fst)
    · exact (hd.density ()).measurable.comp (measurable_fst.sub measurable_snd)
  have hi := (h.curvature_growth hg hw.nonneg hd.nonneg).first_moment.1
  refine ⟨hm,?_,?_,?_,h.curvature_zero hw hd⟩
  · exact (hi.comp_fst (law r)).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun p => h.curvature_bound hw hd p.1 p.2)
  · intro x
    exact Integrable.of_bound hm.of_uncurry_left.aestronglyMeasurable _
      (ae_of_all _ fun y => h.curvature_bound hw hd x y)
  · intro y
    exact hi.mono' hm.of_uncurry_right.aestronglyMeasurable
      (ae_of_all _ fun x => h.curvature_bound hw hd x y)

theorem centered_curvature_bound (h : Slice D r c G) (hw : DiagonalPotential κ W K)
    (hd : DiagonalDensity (kernelDiv κ) (fun _ => f) B) (x y : Cell d) :
    |rowFluctuation (law r) (curvaturePair D r W f) x y| ≤ 2 * curvatureEnvelope D r K B x := by
  haveI := h.probability
  have hh : |∫ y, curvaturePair D r W f x y ∂law r| ≤ curvatureEnvelope D r K B x := by
    simpa only [Real.norm_eq_abs,measureReal_univ_eq_one,mul_one] using
      norm_integral_le_of_norm_le_const (ae_of_all (law r) fun y =>
        show ‖curvaturePair D r W f x y‖ ≤ _ from h.curvature_bound hw hd x y)
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (h.curvature_bound hw hd x y) hh)

end FirstOrder.Slice
end JabinWang
