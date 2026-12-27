import JabinWang.Theorem1Vorticity
import JabinWang.VortexOdd
import JabinWang.Theorem2Closed

/-!
# Theorem 2 for the periodic vortex kernel, including zero viscosity
-/

namespace JabinWang
namespace SquareGreen

open MeasureTheory Filter Set Inviscid
open scoped Topology ContDiff

noncomputable section

variable {r : ℝ → Cell 2 → ℝ} {T σ Γ c M s : ℝ} {φ : ℝ × Cell 2 → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Inviscid

theorem biot_scale (a Γ : ℝ) (j : Fin 2) (x : Cell 2) :
    biot (a * Γ) j x = a * biot Γ j x := by
  rw [biot, biot, kernel_profile, kernel_profile]
  ring

private theorem unit_bound : ∃ A, OddVelocity (biot 1) A := by
  let α := 1 / (2 * Real.pi)
  obtain ⟨B, hB, hb⟩ := (isCorrection α).bound
  exact ⟨|α| + B / 2, by positivity, biot_odd 1, Vortex.biot_distance α hB hb⟩

/-- A single geometric constant controls all circulations. -/
def distanceBound : ℝ := unit_bound.choose

theorem biot_velocity (Γ : ℝ) : OddVelocity (biot Γ) (|Γ| * distanceBound) := by
  have hu : OddVelocity (biot 1) distanceBound := unit_bound.choose_spec
  refine ⟨mul_nonneg (abs_nonneg _) hu.nonneg, biot_odd Γ, fun i x => ?_⟩
  have he : biot Γ i x = Γ * biot 1 i x := by simpa using biot_scale Γ 1 i x
  rw [he, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hu.size i x) (abs_nonneg _)

theorem biot_essential (Γ : ℝ) : EssentialKernel (biot Γ) 0 (|Γ| * distanceBound) 0 := by
  have hv := biot_velocity Γ
  have hk := biot_integrable Γ
  exact ⟨hk.measurable, hk.periodic, hv.nonneg, Or.inr ⟨by decide,
    fun i => ⟨ae_of_all _ (hv.size i), ae_of_all _ (biot_odd Γ i)⟩⟩,
    measurable_const, fun _ _ => rfl, by simp, hk.divergence.action⟩

/-- The conservative form of (4) only needs the regularity in Theorem 2.
One reference representative works for all particle counts and viscosities. -/
theorem theorem2_vorticity {B C J : ℝ} (e : OrthonormalBasis (Fin 2) ℝ E)
    (hT : 0 < T) (hσ : 0 ≤ σ) (hJ : 0 ≤ J) (hM : 0 ≤ M)
    (hr : W1Reference r T 0 B C) (heq : VorticityFlux Γ r σ T)
    (hlog : ∀ᵐ q ∂volume.restrict (Icc 0 T), W1Slice (fun x => Real.log (r q x)) J J)
    (hs : ∀ᵐ q ∂volume.restrict (Icc 0 T), LogHessianSlice (r q) M) :
    ∃ v, ClosedFamily r v e 0 0 (biot Γ) 0 (|Γ| * distanceBound) 0 (Real.exp (-J))
      (theorem2Constant 2 B J M 0 σ T)
      (hessianCoefficient 2 (Real.exp (-J)) B (B * J) M)
      (2 * (2 * (B * J) / Real.exp (-J))) σ T := by
  have hf := (flux_iff_functionFlux hT.le e
    (hr.spatial.mono fun _ h => h.periodic)).mp heq
  simpa [divergenceSize] using theorem2_closed e (by decide : 0 < 2) hT hσ hJ hM
    (no_external_field e) (biot_essential Γ) hr hf hlog hs

end

end SquareGreen

end JabinWang
