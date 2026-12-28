import JabinWang.DivergenceCeiling
import JabinWang.DivergenceUpper

/-!
# Uniform control of the full entropy and integrated information
-/

namespace JabinWang
namespace DivergenceEstimate

open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace

noncomputable section

variable {N d : ℕ} {κ : KernelDistribution d}
  {U : Fin d → Cell d → ℝ} {B : ℝ}

open Finset InteractionFields

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ}
  {W : Fin d → Fin d → Cell d → ℝ}
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {σ T t : ℝ}

local notation "ν" => Measure.pi (fun _ : Fin N => torusVolume d)

theorem bound (hN : 0 < N) (hσ : 0 < σ) (he : Orthonormal ℝ e)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h : ClosedEntropySolution ρ w e F f κ σ T) (h₀ : absoluteKL ν (ρ 0) ≠ ∞)
    (ht : t ∈ Icc 0 T) :
    absoluteKL ν (ρ t) + ENNReal.ofReal (σ / 2) * totalFisher ρ w t ≤
      ENNReal.ofReal (upper (absoluteKL ν (ρ 0)).toReal (growth κ σ) (N * divergenceSize f) t) := by
  have hT := ht.1.trans ht.2
  have hp := absoluteKL_formula (ae_of_all _ (h.nonneg t)) (h.mass t ht)
  have hi := (absoluteKL_formula (ae_of_all _ (h.nonneg 0)) (h.mass 0 (left_mem_Icc.mpr hT))).2
  have hs := h.finiteAt h₀ t ht
  have hf := (totalFisher_finite_iff h.measurable (ae_of_all _ fun _ => h.nonneg _ _)
    hs.fisher.measurable).mpr hs.fisher
  have hu := estimate hN hT hσ he hk hd hF h h₀ ht
  unfold logPairing at hu
  rw [← hp.2, ← hi, mul_right_comm (N:ℝ) t] at hu
  have hl := ENNReal.ofReal_le_ofReal (le_sub_iff_add_le.mpr hu)
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
    ENNReal.ofReal_mul (half_pos hσ).le, ENNReal.ofReal_toReal (hp.1.mpr hs.entropy),
    ENNReal.ofReal_toReal hf] at hl
  exact hl

theorem interval (hN : 0 < N) (hT : 0 ≤ T) (hσ : 0 < σ) (he : Orthonormal ℝ e)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h : ClosedEntropySolution ρ w e F f κ σ T) (h₀ : absoluteKL ν (ρ 0) ≠ ∞) :
    let R := ENNReal.ofReal
      (upper (absoluteKL ν (ρ 0)).toReal (growth κ σ) (N * divergenceSize f) T)
    intervalAbsoluteKL ρ T ≤ R ∧ ENNReal.ofReal σ * totalFisher ρ w T ≤ 2 * R := by
  intro R
  refine ⟨iSup₂_le fun s hs => ?_, ?_⟩
  · have hh := bound hN hσ he hk hd hF h h₀ hs
    exact (le_add_right le_rfl).trans (hh.trans (ENNReal.ofReal_le_ofReal
      (upper_time ENNReal.toReal_nonneg (growth_nonneg κ hσ)
        (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg) hs)))
  · have hh := bound hN hσ he hk hd hF h h₀ (right_mem_Icc.mpr hT)
    have hl : ENNReal.ofReal (σ / 2) * totalFisher ρ w T ≤ R := (le_add_left le_rfl).trans hh
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (zero_le 2))
    rw [← mul_assoc, ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num),
      mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

end

end DivergenceEstimate

end JabinWang
