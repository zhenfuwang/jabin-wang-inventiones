import JabinWang.VorticityEstimator
import JabinWang.Theorem1Vorticity

/-!
# A continuous signed representative solving (4) with the original circulation
-/

namespace JabinWang
namespace SquareGreen

open MeasureTheory Filter Set Inviscid
open scoped Topology ContDiff

noncomputable section

variable {r : ℝ → Cell 2 → ℝ} {T σ Γ c M s : ℝ} {φ : ℝ × Cell 2 → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {v : ℝ → Cell 2 → ℝ} {a b : ℝ}

/-- Properties of a selected signed reference. Its total vorticity is
preserved on the entire closed time interval. -/
structure SignedTrace (r w : ℝ → Cell 2 → ℝ) (Γ σ T : ℝ) : Prop where
  continuous : ContinuousOn (Function.uncurry w) (Icc 0 T ×ˢ univ)
  initial : w 0 =ᵐ[volume] r 0
  agree : ∀ᵐ q ∂volume.restrict (Icc 0 T), w q =ᵐ[volume] r q
  regularity : SignedData w T
  equation : Equation4 Γ w σ T
  conserved : ∀ q ∈ Icc 0 T, (∫ x, w q x ∂torusVolume 2) = ∫ x, r 0 x ∂torusVolume 2

theorem restore_affine (a b : ℝ) (v : ℝ → Cell 2 → ℝ) :
    restore a b v = affine a⁻¹ (-b / a) v := by
  funext q x
  rw [restore, affine]
  ring

theorem restore_trace (hT : 0 ≤ T) (ha : 0 < a) (e : OrthonormalBasis (Fin 2) ℝ E)
    (hv : ReferenceVersion (affine a b r) v T a) (hreg : TorusReference v T a)
    (heq : SpaceTimeFluxEquation (functionKernel (biot (Γ / a))) 0 v e σ T) :
    SignedTrace r (restore a b v) Γ σ T := by
  obtain ⟨hc,hi,h⟩ := restore_version ha hv
  have hm (q : ℝ) (hq : q ∈ Icc 0 T) := (hv.density q hq).2
  have hd : SignedData v T := ⟨hreg.measurable, hreg.periodic,
    integrable_of_integral_eq_one hreg.initial, fun p hp => hreg.spatial p hp⟩
  have he := restore_affine a b v
  refine ⟨hc, hi, h, he.symm ▸ hd.transformed _ _, ?_, ?_⟩
  · have hdata := (hreg.data (referenceExponent_mem 2)).1
    obtain ⟨M₀,_,hs⟩ := hdata.spatial
    have hf := (functionFlux_iff_compact (biot_integrable (Γ / a)).density hT hdata).mpr
      heq.compact
    have hq := (equation4_iff_functionFlux hT e hs).mpr hf
    rw [he]
    exact equation4_affine hT hd.measurable hd.initial hs _ _
      (by rw [inv_mul_eq_div]; exact hq)
  · have mass (q : ℝ) (hq : q ∈ Icc 0 T) :
        (∫ x, restore a b v q x ∂torusVolume 2) = (1 - b) / a := by
      unfold restore
      rw [integral_div, integral_sub (integrable_of_integral_eq_one (hm q hq))
        (integrable_const b), integral_const, measureReal_univ_eq_one, one_smul, hm q hq]
    intro q hq
    rw [mass q hq, ← mass 0 (left_mem_Icc.mpr hT)]
    exact integral_congr_ae (ae_restrict_of_ae hi)

theorem restore_velocity (Γ a b : ℝ) (v : ℝ → Cell 2 → ℝ) (s : ℝ) :
    flow Γ (restore a b v s) = flow (Γ / a) (v s) := by
  rw [restore_affine, flow_affine, inv_mul_eq_div]

end

end SquareGreen

end JabinWang
