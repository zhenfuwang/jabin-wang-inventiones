import JabinWang.ComparisonFisher
import JabinWang.EntropyRescale

/-!
# The paper's coefficient from the linear viscosity estimate
-/

namespace JabinWang

open MeasureTheory Set Filter InteractionFields
open scoped ENNReal Topology RealInnerProductSpace

namespace RoughReference

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {u w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {P Q : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s σ τ θ β K G B c M : ℝ}

open Inviscid

variable {p a b : ℝ × Cell d → ℝ} {g : ℝ → Fin d → Cell d → ℝ}
  {R₀ C L J : ℝ} {vₙ : ℕ → ℝ × Cell d → ℝ}
  {gₙ : ℕ → ℝ → Fin d → Cell d → ℝ}

open SingularFlow

open FirstOrder

variable {T : ℝ}

theorem upper_bound (N : ℕ) {H K L M A : ℝ}
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hs : 0 ≤ s) (hA : A ≤ M)
    (hL : L ^ 2 / 4 ≤ M) (σ τ : ℝ) :
    shiftedUpper N H (A * (4*K + (4*K)^2)) (|σ-τ|/4 * L^2) s ≤
      entropyUpperBound N H (16*M) K σ τ s := by
  have hm := le_trans (by positivity : 0 ≤ L^2/4) hL
  refine le_trans ?_ (entropyUpperBound_rescale hm hK hs ?_)
  · unfold shiftedUpper entropyUpperBound
    refine (sub_le_self _ (by positivity : (0:ℝ) ≤ 1/N)).trans (mul_le_mul
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hA (by positivity)) hs))
      (add_le_add le_rfl ?_) (by positivity) (Real.exp_pos _).le)
    rw [show |σ-τ|/4 * L^2 * s = L^2/4 * s * |σ-τ| by ring]
    refine mul_le_mul_of_nonneg_right (mul_le_mul hL ?_ hs hm) (abs_nonneg _)
    linarith only [mul_nonneg hs (sq_nonneg (4*K))]
  · unfold entropyUpperBound
    positivity

theorem linear_upper (hN : 0 < N) (ht : 0 ≤ t) (hs : 0 ≤ s) (hσ : 0 < σ)
    (hv : ReferenceVersion r v t c) (hρ : ProbabilityData ρ t)
    (κ : KernelDistribution d) (f : Cell d → ℝ) (τ : ℝ) :
    let G := FirstOrder.size r t
    shiftedUpper N (particleEntropy (torusVolume d) (ρ 0) (r 0))
      (quadraticGrowth κ (2*σ) c G) (|σ-τ|/4 * (d * (G/c)) ^ 2) s ≤
        FirstOrder.upper ρ r κ f t σ τ c s := by
  intro G
  let D := divergenceCost σ τ (divergenceSize f)
  let H := normalizedEntropy N (Measure.pi fun _ => torusVolume d) (ρ 0)
  let L := d * (G / c)
  have hd : 0 ≤ D := divergenceCost_nonneg ENNReal.toReal_nonneg
  have hH : 0 ≤ H := by
    unfold H normalizedEntropy
    rw [← (absoluteKL_formula hρ.initial.1 hρ.initial.2).2]
    exact div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  have hb : L^2 / 4 ≤ diffusionConstant d σ H L D := by
    unfold diffusionConstant
    linarith only [sq_nonneg L, show 0 ≤ 2 * H / σ by positivity,
      show 0 ≤ (d : ℝ)^2 / σ^2 by positivity, show 0 ≤ 2 * D / σ by positivity]
  unfold quadraticGrowth
  rw [show 2*σ/2 = σ by ring]
  exact upper_bound N (ENNReal.toReal_nonneg.trans_eq (hv.initial_kl ht hN hρ).2)
    (kernelNorm_nonneg κ) hs (le_max_right _ _) (hb.trans (le_max_left _ _)) σ τ

theorem Estimate.linear (h : Estimate ρ q w e r v κ f t σ τ c)
    (hN : 0 < N) (ht : 0 ≤ t) (hσ : 0 < σ) (hle : σ ≤ τ)
    (hv : ReferenceVersion r v t c) (hρ : ProbabilityData ρ t) (hs : s ∈ Icc 0 t) :
    particleEntropy (torusVolume d) (q s) (v s) + entropyDefect q w f κ τ s / N ≤
      FirstOrder.upper ρ r κ f t σ τ c s := by
  have he := h.bound (2*σ) σ _ (by positivity) (RoughReference.linear hle) (by linarith) s hs
  rw [show σ - 2*σ/2 = 0 by ring, zero_mul, add_zero] at he
  exact he.trans (linear_upper hN ht hs.1 hσ hv hρ κ f τ)

end RoughReference

end JabinWang
