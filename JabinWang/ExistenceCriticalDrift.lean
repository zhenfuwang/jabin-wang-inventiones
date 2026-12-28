import JabinWang.UniformFormApproximation
import JabinWang.MomentTransfer
import JabinWang.ExistenceDriftChange

/-!
# Convergence of the drift for moment-controlled populations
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

namespace UniformDrift

variable {δ : ℝ}

theorem componentChange_top (h : UniformFormApproximation F f e G) (n : ℕ) (j : Fin d) :
    MemLp (componentChange (G n) (G 0) e j) ⊤ (torusVolume d) :=
  (h.bounded n j).sub (h.bounded 0 j)

theorem driftChange_approx (h : UniformFormApproximation F f e G) (hφ : MovingConfiguration φ)
    (v : Population N d T) (n : ℕ) :
    Integrable (driftChange (G n) (G 0) e φ) (law v T) ∧
    (∫ z, driftChange (G n) (G 0) e φ z ∂law v T) =
      ∑ i, ∑ j, ∫ z, componentChange (G n) (G 0) e j (z.2 i) * dx i j φ z ∂law v T :=
  driftChange_integral fun i j => integrable_law_top v le_rfl
    ((moving_top T (dx_moving hφ i j)).mul' (lift_top (componentChange_top h n j) i))

theorem componentChange_limit (h : UniformFormApproximation F f e G)
    (hF : BoundedDivergence F f e) (hl : PopulationLimit U q v) (hU : (U : Filter ℕ) ≤ atTop)
    (hT : 0 ≤ T) (hδ : 0 < δ) (hc : ∀ n, MomentControl P δ (q n))
    (hφ : MovingConfiguration φ) (i : Fin N) (j : Fin d) :
    Integrable (fun z => componentChange F (G 0) e j (z.2 i) * dx i j φ z) (law v T) ∧
    Tendsto (fun n => ∫ z, componentChange (G n) (G 0) e j (z.2 i) * dx i j φ z ∂law (q n) T)
      U (𝓝 (∫ z, componentChange F (G 0) e j (z.2 i) * dx i j φ z ∂law v T)) := by
  obtain ⟨C,hC,ha,he⟩ := h.estimate j
  refine hl.moment_varying (u := fun n => componentChange (G n) (G 0) e j)
    (k := componentChange F (G 0) e j) hU hT hδ hc
    (dx_moving hφ i j).smooth.continuous.measurable (moving_top T (dx_moving hφ i j)) i
    (fun n => componentChange_top h n j) ?_ hC ?_ ?_
  · intro n
    simp only [componentChange,sub_sub_sub_cancel_right]
    exact ((h.divergence n).measurable.inner
      (stronglyMeasurable_const (b := e j))).measurable.sub
        (hF.measurable.inner (stronglyMeasurable_const (b := e j))).measurable
  · simpa only [componentChange,sub_sub_sub_cancel_right] using ha
  simpa only [componentChange,sub_sub_sub_cancel_right] using he

/-- Sum the coordinate limits before identifying the residual of the
limiting density. The reference field is the zeroth approximation. -/
theorem driftChange_limit (h : UniformFormApproximation F f e G)
    (hF : BoundedDivergence F f e) (hl : PopulationLimit U q v) (hU : (U : Filter ℕ) ≤ atTop)
    (hT : 0 ≤ T) (hδ : 0 < δ) (hc : ∀ n, MomentControl P δ (q n))
    (hφ : MovingConfiguration φ) :
    Integrable (driftChange F (G 0) e φ) (law v T) ∧
    Tendsto (fun n => ∫ z, driftChange (G n) (G 0) e φ z ∂law (q n) T) U
      (𝓝 (∫ z, driftChange F (G 0) e φ z ∂law v T)) := by
  have hj := componentChange_limit h hF hl hU hT hδ hc hφ
  obtain ⟨hi,he⟩ := driftChange_integral fun i j => (hj i j).1
  refine ⟨hi,?_⟩
  have hn (n) := (driftChange_approx h hφ (q n) n).2
  simp only [he,hn]
  exact tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ => (hj i j).2

end UniformDrift

end Existence

end

end JabinWang
