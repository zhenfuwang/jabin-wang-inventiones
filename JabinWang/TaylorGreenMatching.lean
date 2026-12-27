import JabinWang.TaylorGreenUniform
import JabinWang.InviscidEqualRate
import JabinWang.FluidNormalization

/-!
# A single entropy growth exponent for all Taylor–Green viscosities and horizons
-/

namespace JabinWang
namespace TaylorGreen

open MeasureTheory Set Filter Fluid SquareGreen
open Waves (k k_pos)
open scoped ContDiff Topology

noncomputable section

variable {σ T t : ℝ}


open Inviscid

variable {N : ℕ} {τ a : ℝ} {ρ : ℝ → (Fin N → Cell 2) → ℝ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {e : Fin 2 → E}

theorem initial_eq (τ σ : ℝ) : density τ 0 = density σ 0 := by
  funext x
  rw [initial, initial]

theorem normalized_eq (σ : ℝ) : normalized (velocity σ) scale = density σ := by
  rw [normalized, curl_velocity]
  rfl

theorem matching_laws (e : OrthonormalBasis (Fin 2) ℝ E) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ T : ℝ, 0 < T → ∀ τ : ℝ, 0 < τ → ∀ N : ℕ, 0 < N →
      (∃ ρ : ℝ → (Fin N → Cell 2) → ℝ, ProductLaw ρ e (density τ 0) circulation τ T) ∧
      ∀ ρ : ℝ → (Fin N → Cell 2) → ℝ, ProductLaw ρ e (density τ 0) circulation τ T →
        intervalKL ρ (density τ) T ≤ ENNReal.ofReal ((Real.exp (L * T) - 1) / N) := by
  obtain ⟨B,J,M,hB,hJ,hM,hh⟩ := uniform_controls
  have hU := hessianCoefficient_pos 2 (Real.exp (-J)) B (B * J) hM
  have hA := (biot_velocity circulation).nonneg
  refine ⟨_,mul_nonneg hU.le hA,fun T hT τ hτ N hN => ?_⟩
  have hr := reference hτ.le T
  have hb : W1Reference (density τ) T 0 B B :=
    ⟨hr.smooth.continuous.measurable,hr.periodic 0,mass _ _,
      (ae_restrict_mem measurableSet_Icc).mono fun s hs => ae_of_all _ fun x =>
        (by norm_num : (0 : ℝ) ≤ 1/2).trans (hr.lower s hs x),
      (ae_restrict_mem measurableSet_Icc).mono fun s hs => (hh τ hτ.le s hs.1).1,hB,hB⟩
  obtain ⟨_,_,hs⟩ := ((hr.regularity hT.le).data (referenceExponent_mem 2)).1.spatial
  have hflux := (equation4_iff_flux hT.le hs).mp (density_equation τ hT)
  obtain ⟨v,hv⟩ := theorem2_vorticity e hT hτ.le hJ hM hb hflux
    ((ae_restrict_mem measurableSet_Icc).mono fun s h => (hh τ hτ.le s h.1).2.1)
    ((ae_restrict_mem measurableSet_Icc).mono fun s h => (hh τ hτ.le s h.1).2.2)
  refine ⟨product_law hN hT hτ e circulation hv.reference, fun ρ hρ => ?_⟩
  have he := (hρ.comparison hN hT hv hr.smooth.continuous.continuousOn).2.cancel
  exact he.product_rate hN hU.le hA (hρ.initial_kl hT.le hv.reference)

end

end TaylorGreen

end JabinWang
