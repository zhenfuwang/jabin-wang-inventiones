import JabinWang.WeakScoreRows
import JabinWang.TorusSlope

/-!
# The absolute matrix interaction with a Lipschitz reference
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
  {D : InteractionFields (Cell d) d} {f : Cell d → ℝ} {A C J : ℝ}
  {μ : Measure (ℝ × (Fin N → Cell d))} [IsProbabilityMeasure μ]

variable {k : Fin (d*d)}

open InteractionFields

theorem ParticleSection.signed_matrix (h : ParticleSection ρ u e s)
    (hr : RelativeFlow.State r g c G) (hb : ∀ j x, |g j x| ≤ M)
    (he : Orthonormal ℝ e) (hk : KernelSplit κ W 0 K) :
    let D := reverseFields W g
    signedInteraction (particleSlice ρ s) κ r g =
      -(scoreFluctuation (law r) (density ρ s r) (residual D r u e s)
        (matrixDirections e (fun _ _ => 1)) (reversed D r) +
        pairAverage (law r) (density ρ s r) (centered D r)) := by
  intro D
  haveI := h.probability
  have ht := (hr.rows hk hb).reversed_matrix (h.slice_change hr) h.scored he
  rw [h.scored.transfer hk hr,ht]
  simp only [Pi.zero_apply,fluct,empiricalRowMean,rowFluctuation,integral_zero,sub_zero,
    sum_const_zero,zero_div,mul_zero,add_zero]
  congr 2
  apply congrArg₂ (· - ·)
  · refine sum_congr rfl fun i _ => ?_
    rw [← finProdFinEquiv.sum_comp,Fintype.sum_prod_type]
    simp only [reverseFields,reversed,score,translatedMatrix,row,col,Equiv.symm_apply_apply]
    rfl
  · refine sum_congr rfl fun i _ => ?_
    rw [← finProdFinEquiv.sum_comp,Fintype.sum_prod_type]
    simp only [reverseFields,columnMean,reversed,score,translatedMatrix,row,col,Equiv.symm_apply_apply]
    rfl

noncomputable def matrixScoreCost (d : ℕ) (β L K : ℝ) : ℝ :=
  16 * Real.exp 1 ^ 2 * L ^ 2 * ((d : ℝ) ^ 3 / β * K ^ 2 + 3 * d ^ 2 * K)

theorem ParticleSection.matrix_estimate (h : ParticleSection ρ u e s)
    (hr : RelativeFlow.State r g c G) (hM : 0 ≤ M) (hb : ∀ j x, |g j x| ≤ M)
    (hN : 0 < N) (hβ : 0 < β) (he : Orthonormal ℝ e) (hk : KernelSplit κ W 0 K)
    (hK : 0 ≤ K) :
    |signedInteraction (particleSlice ρ s) κ r g| ≤
      β / 4 * sliceFisher ρ u e r g s +
      matrixScoreCost d β (M / c) K * (particleEntropy (torusVolume d) (ρ s) r + 1/N) := by
  haveI := hr.probability
  have hc := hr.positive
  let D := reverseFields W g
  have ht := hr.rows hk hb
  let A := 3 * (d : ℝ) ^ 2 * (M / c) ^ 2 * K
  have hA : 0 ≤ A := by unfold A; positivity
  let P : InteractionSplit (law r) :=
    ⟨d*d,reversed D r,M/c*K,d/β,centered D r,fun _ => A,A,ht.meas,by positivity,
      ht.bound,by positivity,ht.centered_meas,ht.centered_cancellations,fun _ => hA,
      ae_of_all _ ht.centered_bound,
      LpGrowth.of_bound measurable_const hA (fun _ => (abs_of_nonneg hA).le),hA⟩
  have hcst : P.coefficient = matrixScoreCost d β (M / c) K := by
    simp only [InteractionSplit.coefficient,P,matrixScoreCost,A,Nat.cast_mul]
    ring
  rw [← hcst,h.signed_matrix hr hb he hk,abs_neg]
  exact h.estimate hr hN hβ P (matrixDirections e (fun _ _ => 1))
    (Nat.cast_nonneg d) rfl (fun x v => by
      simpa using matrix_projection_le (b := fun _ _ => (1:ℝ)) (G := 1) he (by simp) x v)
    (abs_add_le _ _)
end JabinWang
