import JabinWang.BoundedTransfer
import JabinWang.ReferenceRatios

/-!
# The signed bound of Lemma 4 at a prescribed potential size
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

/-- The quantity denoted by M_L² in Lemma 4. B bounds the velocity
and K bounds a potential for its divergence. -/
noncomputable def lemma4Cost (d : ℕ) (β c M B K : ℝ) :=
  (B + K) * (M / c) + d / β * K ^ 2

theorem DiagonalDensity.div_size (hl : DiagonalDensity κ L B) :
    FrobeniusSize (kernelDiv κ) B := by
  refine ⟨fun _ => L, hl.nonneg, ?_, fun _ j => (hl.density j).measurable,
    fun _ j => (hl.density j).periodic, fun x => by simpa using hl.bound x⟩
  intro a φ hφ
  exact congrArg Neg.neg (sum_congr rfl fun j _ => (hl.density j).action _ (hφ.partial j))

set_option maxHeartbeats 500000 in
theorem lemma4_of_potential (hN : 0 < N) (hβ : 0 < β) (he : Orthonormal ℝ e)
    (h : ParticleSection ρ u e s) (hr : RelativeFlow.State r g c G) (hm : GradientSize g M)
    (hl : DiagonalDensity κ L B) (hu : DiagonalPotential (kernelDiv κ) (fun _ => U) K) :
    |signedInteraction (particleSlice ρ s) κ r g| ≤
      β / 4 * sliceFisher ρ u e r g s +
      32 * Real.exp 1 ^ 2 * lemma4Cost d β c M B K *
        (particleEntropy (torusVolume d) (ρ s) r + 1 / N) := by
  haveI := hr.probability
  have hK := hu.nonneg
  have hB := hl.nonneg
  have hM := hm.nonneg
  have hc := hr.positive
  let C := 2 * ((B + K) * (M / c))
  have hC : 0 ≤ C := by unfold C; positivity
  have hz := hl.cancellation hu hr
  let P : InteractionSplit (law r) :=
    ⟨d,(fun j x y => U j (x-y)),K,1 / β,rowFluctuation (law r) (remainderPair L U r g),
      (fun _ => C),C,fun j => (hu.measurable () j).comp (measurable_fst.sub measurable_snd),
      hK,fun j _ _ => hu.entry () j _,by positivity,hz.measurable_row,hz.centered,
      fun _ => hC,hl.remainder_bound hu hr hm,LpGrowth.constant _ hC,hC⟩
  have hproj (_ : Cell d) (v : E) : ∑ j, ⟪v,e j⟫ ^ 2 ≤ 1 * ‖v‖ ^ 2 := by
    simpa using vector_projection_le he v
  have hi := h.bounded_transfer hr he hl hu
  have hq := h.estimate hr hN hβ P (fun j _ => e j) zero_le_one rfl hproj
    ((congrArg abs hi).trans_le (abs_sub _ _))
  have hH : 0 ≤ particleEntropy (torusVolume d) (ρ s) r :=
    ((h.tilted hr hN).1.normalizedEntropy_nonneg N).trans_eq (h.tilted hr hN).2
  refine hq.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity)))
  simp only [InteractionSplit.coefficient,P,C,lemma4Cost]
  have hh : 0 ≤ 16 * Real.exp 1 ^ 2 * (d / β * K ^ 2) := by positivity
  linear_combination hh
end JabinWang
