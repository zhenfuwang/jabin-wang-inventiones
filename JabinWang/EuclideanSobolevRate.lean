import JabinWang.EuclideanSobolev
import JabinWang.UniformSobolevRate

/-!
# Sub-square-root orders for the Euclidean gradient
-/

namespace JabinWang
open MeasureTheory Set Filter Real
open scoped ENNReal Topology

variable {N k d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {t s c M B I L : ℝ}

/-- For the Euclidean gradient the simultaneous estimate costs only
one factor of the marginal order on the inverse square root scale. -/
theorem GradientSlab.euclidean_sobolev_rate (e : OrthonormalBasis (Fin d) ℝ E)
    (h : GradientSlab ρ w e t) (hex : ExchangeableOn ρ t) (hc : 0 < c) (ht : 0 ≤ t)
    (hs : ScoreSlab r t c M) (hv : ReferenceVersion r v t c) (hk : 0 < k)
    {C D : ℝ} (hu : essentialMarginalError k ρ r t ≤ ENNReal.ofReal (√(2 * k * C) / √N))
    (hi : fisherIntegral ρ w e r t ≤ D / N) :
    euclideanSobolevError k ρ w e r t ≤ ENNReal.ofReal
      ((t * √(2*C) + √t * √D + t * √(2*C) * (d * (M / c))) * (k / √N)) := by
  refine (h.euclidean_sobolev e hex hc ht hs hv hk (by positivity) hu hi).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hk' : √k ≤ (k : ℝ) := by
    rw [Real.sqrt_le_iff]
    exact ⟨Nat.cast_nonneg _, by nlinarith [show (1 : ℝ) ≤ k by exact_mod_cast hk]⟩
  rw [show 2 * (k : ℝ) * C = k * (2*C) by ring, Real.sqrt_mul (Nat.cast_nonneg k),
    Real.sqrt_mul (Nat.cast_nonneg k), Real.sqrt_div' _ (Nat.cast_nonneg _)]
  calc
    _ = (t * √(2*C) + √t * √D) * (√k / √N) +
        t * √(2*C) * (d * (M / c)) * (k / √N) := by
          have he := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k)
          linear_combination (t * √(2*C) * (d * (M / c)) / √N) * he
    _ ≤ _ := by
      rw [add_mul (t * _ + _)]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hk' (Real.sqrt_nonneg _)) (by positivity)) le_rfl

end JabinWang
