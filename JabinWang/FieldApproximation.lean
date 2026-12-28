import JabinWang.FieldPreserving

/-!
# Form convergence of fields with the prescribed divergence
-/

namespace JabinWang

open MeasureTheory Filter Set Finset
open scoped ENNReal Topology RealInnerProductSpace ContDiff
noncomputable section

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f : Cell d → ℝ} {e : Fin d → E}
  {V : Fin d → Cell d → ℝ} {φ : Cell d → ℝ}

/-- Approximation componentwise, with exactly the same prescribed
distributional divergence throughout the sequence. -/
structure FieldApproximation (F : Cell d → E) (f : Cell d → ℝ)
    (e : Fin d → E) (G : ℕ → Cell d → E) : Prop where
  divergence : ∀ n, BoundedDivergence (G n) f e
  bounded : ∀ n j, MemLp (fieldComponent (G n) e j) ∞ (torusVolume d)
  convergence : ∀ j, FormApproximation (fun n => fieldComponent (G n) e j) (fieldComponent F e j)

def FieldApproximable (F : Cell d → E) (e : Fin d → E) : Prop :=
  ∀ j, FormApproximable (fieldComponent F e j)

theorem FieldApproximable.of_memLp {r : ℝ} (h : BoundedDivergence F f e) (hd : 1 < d)
    (hr : 1 < r) (hle : (d:ℝ) / 2 ≤ r)
    (hi : MemLp F (ENNReal.ofReal r) (torusVolume d)) : FieldApproximable F e :=
  fun j => FormApproximable.of_memLp hd hr hle
    (h.measurable.inner (stronglyMeasurable_const (b := e j))).measurable
    (h.component_periodic j) (hi.inner_const (𝕜 := ℝ) (e j))

theorem FieldApproximable.approximation (h : FieldApproximable F e) (hd : 1 < d)
    (he : Orthonormal ℝ e) (hF : BoundedDivergence F f e) :
    ∃ G, FieldApproximation F f e G := by
  obtain ⟨V,hv⟩ := hF.correction
  let G := fun n => PeriodicFlow.smoothField e (FieldCorrection.coefficient F e V n)
  have hc (n j) : fieldComponent (G n) e j = FieldCorrection.coefficient F e V n j :=
    PeriodicFlow.smooth_component he _ _
  refine ⟨G,FieldCorrection.divergence hF hv he,fun n j => ?_,fun j => ?_⟩
  · rw [hc]
    exact FieldCorrection.coefficient_top hF hv _ _
  have hb := FormApproximable.of_top hd (hv.measurable j) (hv.periodic j) (hv.bounded j)
  have ha : FormApproximable (FieldCorrection.remainder F e V j) := (h j).sub hb
  have ht := ha.smooth hd (FieldCorrection.integrable hF hv j)
    (FieldCorrection.invariant hF hv j)
  intro ε hε
  filter_upwards [ht ε hε] with n hn
  rw [hc]
  have heq (x) : FieldCorrection.coefficient F e V n j x - fieldComponent F e j x =
      smoothSeq volume (FieldCorrection.remainder F e V j) n x -
        FieldCorrection.remainder F e V j x := by
    unfold FieldCorrection.coefficient FieldCorrection.remainder
    ring
  simpa only [heq] using hn

variable {G : ℕ → Cell d → E}

theorem FieldApproximation.multiplier (h : FieldApproximation F f e G) (n : ℕ) :
    FieldMultiplier (G n) e :=
  fun j => TorusMultiplier.of_top (h.bounded n j)

end

end JabinWang
