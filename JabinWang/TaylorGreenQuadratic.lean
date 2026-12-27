import JabinWang.TaylorGreenMatching
import JabinWang.ParticleKLChange

/-!
# A quadratic viscosity error for Taylor–Green vortices up to the Euler endpoint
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

def quadraticScale (N : ℕ) (σ τ : ℝ) := 1 / (N : ℝ) + (σ - τ) ^ 2

def quadraticConstant (L T : ℝ) := max (2 * (Real.exp (L * T) - 1)) (2 * (k ^ 2 * T) ^ 2)

theorem quadraticConstant_pos (L : ℝ) (hT : 0 < T) : 0 < quadraticConstant L T := by
  have hk := k_pos
  exact lt_of_lt_of_le (by positivity) (le_max_right _ _)

theorem entropy_change {b : ℝ} (hσ : 0 ≤ σ)
    (hρ : ProductLaw ρ e (density τ 0) circulation τ T) (hN : 0 < N)
    (hb : 0 ≤ b) (hkl : intervalKL ρ (density τ) T ≤ ENNReal.ofReal b) :
    intervalKL ρ (density σ) T ≤
      ENNReal.ofReal (2 * b + 2 * (k ^ 2 * T) ^ 2 * (σ - τ) ^ 2) := by
  refine iSup₂_le fun s hs => ?_
  have hm (ν : ℝ) : Measurable (density ν s) :=
    ((density_smooth ν).slice s).1.continuous.measurable
  have h := particleKL_change hN (ae_of_all _ (hρ.limit.nonneg s))
    (hρ.limit.mass s hs) (by norm_num : (0 : ℝ) < 1/2)
    (bounds hρ.positive.le hs.1) (mass _ _) (hm τ)
    (bounds hσ hs.1) (mass _ _) (hm σ) (density_gap hσ hρ.positive.le hs) hb
    ((particleKL_le_intervalKL hs).trans hkl)
  refine h.trans_eq (congrArg ENNReal.ofReal ?_)
  rw [mul_pow, sq_abs]
  ring

/-- The exponent is independent of the particle viscosity, the reference
viscosity, the particle number and the observation horizon. -/
theorem quadratic_entropy (e : OrthonormalBasis (Fin 2) ℝ E) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ T : ℝ, 0 < T → ∀ σ : ℝ, 0 ≤ σ → ∀ τ : ℝ, 0 < τ →
      ∀ N : ℕ, 0 < N →
      (∃ ρ : ℝ → (Fin N → Cell 2) → ℝ, ProductLaw ρ e (density σ 0) circulation τ T) ∧
      ∀ ρ : ℝ → (Fin N → Cell 2) → ℝ, ProductLaw ρ e (density σ 0) circulation τ T →
        intervalKL ρ (density σ) T ≤ ENNReal.ofReal
          (2 * ((Real.exp (L * T) - 1) / N) + 2 * (k ^ 2 * T) ^ 2 * (σ - τ) ^ 2) := by
  obtain ⟨L,hL,h⟩ := matching_laws e
  refine ⟨L,hL,fun T hT σ hσ τ hτ N hN => ?_⟩
  rw [initial_eq σ τ]
  have hn := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hL hT.le))
  obtain ⟨hex,hb⟩ := h T hT τ hτ N hN
  exact ⟨hex, fun ρ hρ => entropy_change hσ hρ hN (div_nonneg hn (Nat.cast_nonneg _)) (hb ρ hρ)⟩

theorem quadratic_estimates {L : ℝ} (hT : 0 < T) (hσ : 0 ≤ σ) (hN : 0 < N)
    (hρ : ProductLaw ρ e (density σ 0) circulation τ T)
    (hkl : intervalKL ρ (density σ) T ≤ ENNReal.ofReal
      (2 * ((Real.exp (L * T) - 1) / N) + 2 * (k ^ 2 * T) ^ 2 * (σ - τ) ^ 2)) :
    ProductEstimates ρ (density σ) T (quadraticConstant L T) (quadraticScale N σ τ) := by
  apply hρ.estimates hN (reference hσ T) (by norm_num) (quadraticConstant_pos L hT).le
    (le_add_of_nonneg_right (sq_nonneg _))
  refine hkl.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_add, ← mul_div_assoc, mul_one_div]
  exact add_le_add (div_le_div_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

end

end TaylorGreen

end JabinWang
