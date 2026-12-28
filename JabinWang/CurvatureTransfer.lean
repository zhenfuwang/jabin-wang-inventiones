import JabinWang.CurvatureExpansion
import JabinWang.MatrixTransfer

/-!
# Exact signed decomposition with a bounded divergence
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

set_option maxHeartbeats 600000 in
/-- The Hessian and the divergence form one centered kernel. Their
separate particle expectations need not be small. -/
theorem matrix_transfer (h : Slice D r c G) (hs : ParticleSection ρ u e s)
    (he : Orthonormal ℝ e) (hw : DiagonalPotential κ W K)
    (hd : DiagonalDensity (kernelDiv κ) (fun _ => f) B) :
    signedInteraction (particleSlice ρ s) κ r D.grad =
      scoreFluctuation (law r) (density ρ s r) (fun i x => sliceResidual u e r D.grad i (s,x))
        (matrixDirections e (score D r)) (translatedMatrix W) +
      pairAverage (law r) (density ρ s r) (rowFluctuation (law r) (curvaturePair D r W f)) := by
  haveI := h.probability
  haveI := hs.probability
  obtain ⟨A,hr⟩ := h.state
  let a := fun i k (z : ℝ × (Fin N → Cell d)) =>
    difference D r u e i (col k) z * score D r (row k) (z.2 i)
  let b := fun i k (z : ℝ × (Fin N → Cell d)) => ratio D r k (z.2 i)
  have ha (i k) : Integrable (a i k) (particleSlice ρ s) :=
    (h.difference_integrable hs.scored i (col k)).mul_of_top_left
      (bounded_cell_comp _ (hs.scored.position i).measurable (h.score_meas _) (h.score_bound _))
  have hi (i k) {p : ℝ × (Fin N → Cell d) → ℝ} (hp : Integrable p (particleSlice ρ s)) :
      Integrable (fun z => p z * fluct r (translatedMatrix W k) i z) (particleSlice ρ s) :=
    (weighted_centered_row (law r) hp (translatedMatrix_measurable hw.measurable k)
      (translatedMatrix_bound hw.entry k) i).1
  have hscore (i k z) :
      ⟪sliceResidual u e r D.grad i z,matrixDirections e (score D r) k (z.2 i)⟫ = a i k z := by
    rw [matrixDirections,real_inner_smul_right,sliceResidual_inner he,mul_comm]
    rfl
  have hsum (i k) :
      (∫ z, weight D r (fun z => z.2 i) (component u e i) k z *
        fluct r (translatedMatrix W k) i z ∂particleSlice ρ s) =
      (∫ z, a i k z * fluct r (translatedMatrix W k) i z ∂particleSlice ρ s) +
      (∫ z, ratio D r k (z.2 i) * fluct r (translatedMatrix W k) i z ∂particleSlice ρ s) := by
    have hb : Integrable (b i k) (particleSlice ρ s) := h.ratio_integrable (hs.scored.position i) k
    change _ = _ + ∫ z, b i k z * fluct r (translatedMatrix W k) i z ∂particleSlice ρ s
    rw [← integral_add (hi i k (ha i k)) (hi i k hb)]
    simp only [weight,a,b,difference,add_mul]
  rw [signedInteraction,h.velocity_matrix hs.scored hw,
    hs.score_expansion hr (translatedMatrix_measurable hw.measurable) (translatedMatrix_bound hw.entry)
      hscore ha,h.curvature_pair hs hw hd]
  simp only [hsum,sum_add_distrib,add_div,neg_div,neg_neg]
  ring

end FirstOrder.Slice
end JabinWang
