import JabinWang.ExistenceDriftChange

/-!
# Convergence of all external field terms in the weak equation
-/

namespace JabinWang
noncomputable section

namespace Existence

open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace ContDiff

variable {N d : ℕ} {T K C ε : ℝ} {U : Ultrafilter ℕ} {v : Population N d T}
  {q : ℕ → Population N d T} {b g : SpaceTime N d → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d} {σ : ℝ}
  {P : Initial N d} {φ : SpaceTime N d → ℝ} {w : Fin N → SpaceTime N d → E}

variable {e : Fin d → E} {G : ℕ → Cell d → E} {H : Cell d → E}

theorem componentChange_limit (h : FieldApproximation F f e G)
    (hF : BoundedDivergence F f e) (hl : PopulationLimit U q v) (hU : (U : Filter ℕ) ≤ atTop)
    (hc : ∀ n, FormControl (q n) K) (hφ : MovingConfiguration φ) (i : Fin N) (j : Fin d) :
    Integrable (fun z => componentChange F (G 0) e j (z.2 i) * dx i j φ z) (law v T) ∧
    Tendsto (fun n => ∫ z, componentChange (G n) (G 0) e j (z.2 i) * dx i j φ z ∂law (q n) T)
      U (𝓝 (∫ z, componentChange F (G 0) e j (z.2 i) * dx i j φ z ∂law v T)) := by
  refine hl.form_varying hU hc (dx_moving hφ i j) i
    ((h.convergence j).difference (fieldComponent (G 0) e j))
    (fun n => componentChange_top h n j) ?_ ?_
  · intro n
    simp only [componentChange,sub_sub_sub_cancel_right]
    exact ((h.divergence n).measurable.inner
      (stronglyMeasurable_const (b := e j))).measurable.sub
        (hF.measurable.inner (stronglyMeasurable_const (b := e j))).measurable
  intro n a
  simp only [componentChange,sub_sub_sub_cancel_right]
  exact ((h.divergence n).component_periodic j a).sub (hF.component_periodic j a)

/-- Sum the coordinate limits before identifying the residual of the
limiting density. The reference field is the zeroth approximation. -/
theorem driftChange_limit (h : FieldApproximation F f e G)
    (hF : BoundedDivergence F f e) (hl : PopulationLimit U q v) (hU : (U : Filter ℕ) ≤ atTop)
    (hc : ∀ n, FormControl (q n) K) (hφ : MovingConfiguration φ) :
    Integrable (driftChange F (G 0) e φ) (law v T) ∧
    Tendsto (fun n => ∫ z, driftChange (G n) (G 0) e φ z ∂law (q n) T) U
      (𝓝 (∫ z, driftChange F (G 0) e φ z ∂law v T)) := by
  have hj := componentChange_limit h hF hl hU hc hφ
  obtain ⟨hi,he⟩ := driftChange_integral fun i j => (hj i j).1
  refine ⟨hi,?_⟩
  have hn (n) := (driftChange_approx h hφ (q n) n).2
  simp only [he,hn]
  exact tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ => (hj i j).2

end Existence

end

end JabinWang
