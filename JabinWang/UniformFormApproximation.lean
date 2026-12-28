import JabinWang.FieldFormNorm
import JabinWang.ActionConvergence

/-!
# Uniform quadratic bounds with a fixed divergence
-/

namespace JabinWang

open MeasureTheory Filter Set Finset
open scoped ENNReal Topology RealInnerProductSpace ContDiff
noncomputable section

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f : Cell d → ℝ} {e : Fin d → E}
  {V : Fin d → Cell d → ℝ} {φ : Cell d → ℝ}

/-- The component errors converge in L¹. Their quadratic estimates are
uniform along the sequence, with constants allowed to depend on the
component. The divergence stays exactly fixed. -/
structure UniformFormApproximation (F : Cell d → E) (f : Cell d → ℝ)
    (e : Fin d → E) (G : ℕ → Cell d → E) : Prop where
  divergence : ∀ n, BoundedDivergence (G n) f e
  bounded : ∀ n j, MemLp (fieldComponent (G n) e j) ∞ (torusVolume d)
  estimate : ∀ j, ∃ C : ℝ, 0 < C ∧
    (∀ n, FormBound (fun x => fieldComponent (G n) e j x - fieldComponent F e j x) C) ∧
    Tendsto (fun n => ∫ x, ‖fieldComponent (G n) e j x - fieldComponent F e j x‖
      ∂torusVolume d) atTop (𝓝 0)

theorem UniformFormApproximation.multiplier {G : ℕ → Cell d → E}
    (h : UniformFormApproximation F f e G) (n : ℕ) : FieldMultiplier (G n) e :=
  fun j => TorusMultiplier.of_top (h.bounded n j)

theorem FieldCorrection.form_remainder (hv : FieldCorrection V f) (he : Orthonormal ℝ e)
    (hF : BoundedDivergence F f e) (hb : FormMultiplier (fun x => ‖F x‖)) (j : Fin d) :
    FormMultiplier (remainder F e V j) := by
  obtain ⟨C,hC⟩ := hb
  have hc : FormBound (fieldComponent F e j) C := by
    refine hC.mono (hF.measurable.inner (stronglyMeasurable_const (b := e j))).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    simpa [fieldComponent,he.norm_eq_one j] using abs_real_inner_le_norm (F x) (e j)
  obtain ⟨B,hB⟩ := (TorusMultiplier.of_top (hv.bounded j)).formMultiplier
  exact ⟨C+B,by simpa only [remainder,sub_eq_add_neg] using hc.add hB.neg⟩

/-- Fix the correction explicitly so that componentwise information
about the smoothing can be retained as well. -/
theorem FieldCorrection.uniform (hv : FieldCorrection V f)
    (hF : BoundedDivergence F f e) (he : Orthonormal ℝ e)
    (hb : FormMultiplier (fun x => ‖F x‖)) :
    UniformFormApproximation F f e
      (fun n => PeriodicFlow.smoothField e (FieldCorrection.coefficient F e V n)) := by
  let G := fun n => PeriodicFlow.smoothField e (FieldCorrection.coefficient F e V n)
  change UniformFormApproximation F f e G
  have hc (n j) : fieldComponent (G n) e j = FieldCorrection.coefficient F e V n j :=
    PeriodicFlow.smooth_component he _ _
  refine ⟨FieldCorrection.divergence hF hv he,fun n j => ?_,fun j => ?_⟩
  · rw [hc]
    exact FieldCorrection.coefficient_top hF hv _ _
  have heq (n x) : fieldComponent (G n) e j x - fieldComponent F e j x =
      smoothSeq volume (FieldCorrection.remainder F e V j) n x -
        FieldCorrection.remainder F e V j x := by
    rw [hc]
    unfold FieldCorrection.coefficient FieldCorrection.remainder
    ring
  obtain ⟨C,hC⟩ := hv.form_remainder he hF hb j
  have hp := FieldCorrection.invariant hF hv j
  have hi := periodic_locallyIntegrable hp (FieldCorrection.integrable hF hv j)
  simp only [heq]
  refine ⟨C+C+1,by linarith [hC.nonneg],fun n => ?_,(smoothSeq_torus_L1 hi).integral_norm_sub⟩
  simpa only [sub_eq_add_neg] using
    ((hC.smooth hp n).add hC.neg).bound (le_add_of_nonneg_right zero_le_one)

/-- Subtract a bounded field carrying the divergence, smooth the
solenoidal part and then add back the same correction. -/
theorem BoundedDivergence.uniform_approximation (hF : BoundedDivergence F f e)
    (he : Orthonormal ℝ e) (hb : FormMultiplier (fun x => ‖F x‖)) :
    ∃ G, UniformFormApproximation F f e G := by
  obtain ⟨V,hv⟩ := hF.correction
  exact ⟨_,hv.uniform hF he hb⟩

end

end JabinWang
