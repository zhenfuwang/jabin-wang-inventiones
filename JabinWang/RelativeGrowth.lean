import JabinWang.QuadraticSlab

/-!
# Separate contributions of the kernel and its divergence to the growth rate
-/

namespace JabinWang
open MeasureTheory Filter Real Finset
open Set (Icc Ioc)
open scoped ENNReal Topology

namespace RelativeFlow

variable {d : ℕ} {c b C G τ σ K L : ℝ} {p q f g A B : Cell d → ℝ}
  {P Q V W : Fin d → Cell d → ℝ}

/-- Only the divergence contributes without a factor of the comparison score. -/
noncomputable def coefficient (κ : KernelDistribution d) (L : ℝ) : ℝ :=
  negativeNorm (kernelDiv κ) + d * L * negativeNorm κ

noncomputable def growth (κ : KernelDistribution d) (τ L : ℝ) : ℝ :=
  d * (coefficient κ L ^ 2 / τ + 2 * L * coefficient κ L)

theorem coefficient_nonneg (κ : KernelDistribution d) (hL : 0 ≤ L) :
    0 ≤ coefficient κ L := add_nonneg (negativeNorm_nonneg _)
  (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hL) (negativeNorm_nonneg _))

theorem growth_nonneg (κ : KernelDistribution d) (hτ : 0 < τ) (hL : 0 ≤ L) :
    0 ≤ growth κ τ L := by
  have := coefficient_nonneg κ hL
  unfold growth
  positivity

private theorem absorb (τ σ L a m z : ℝ) (hτ : 0 < τ) :
    -τ * z ^ 2 + |σ - τ| * L * z + a * m * z ≤
      viscosityRate σ τ L + a ^ 2 / (2 * τ) * m ^ 2 := by
  have h := add_nonneg (sq_nonneg (τ * z - |σ - τ| * L)) (sq_nonneg (τ * z - a * m))
  rw [sub_sq,sub_sq,mul_pow |σ - τ|,sq_abs] at h
  unfold viscosityRate
  field_simp
  linarith only [h]

/-- Sum the coordinatewise estimates before applying Pinsker. -/
theorem sum_bound {m S H : ℝ} (κ : KernelDistribution d) (hτ : 0 < τ) (σ : ℝ)
    (hL : 0 ≤ L) (hm : 0 ≤ m) (hh : m ^ 2 ≤ 2 * H)
    (J : Fin d → ℝ) (hs : S ≤ (∑ j, J j) + d * (m * L)) :
    (∑ j, (-τ * J j ^ 2 + |σ - τ| * L * J j + negativeNorm κ * S * L * m)) +
      negativeNorm (kernelDiv κ) * S * m ≤
      growth κ τ L * H + d * viscosityRate σ τ L := by
  let a := coefficient κ L
  have ha : 0 ≤ a := coefficient_nonneg κ hL
  have he := mul_le_mul_of_nonneg_left hs (mul_nonneg ha hm)
  have hx := sum_le_sum (s := univ) fun j _ => absorb τ σ L a m (J j) hτ
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.mul_sum univ J (a * m)] at hx
  have hg := mul_le_mul_of_nonneg_left hh
    (show 0 ≤ (d : ℝ) * (a ^ 2 / (2 * τ) + L * a) by positivity)
  rw [show growth κ τ L = d * (a ^ 2 / (2 * τ) + L * a) * 2 by
    unfold growth
    change (d : ℝ) * (a ^ 2 / τ + 2 * L * a) = _
    field_simp]
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hcost : (d : ℝ) * (negativeNorm κ * S * L * m) +
      negativeNorm (kernelDiv κ) * S * m = a * m * S := by
    unfold a coefficient
    ring
  rw [add_assoc _ ((d : ℝ) * _), hcost]
  linarith only [he,hx,hg]

private theorem cost_bounds (d : ℕ) (hτ : 0 < τ) (L : ℝ) :
    (d * L ^ 2 / (τ / 2) * (d * d : ℝ)) * (1/2) ≤ FirstOrder.cost d (τ/2) L ∧
      2 * (d : ℝ) ^ 2 * L ^ 2 ≤ FirstOrder.cost d (τ/2) L := by
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr zero_le_one
  have h₁ : (1:ℝ)/2 ≤ (4 * Real.exp 1)^2 := by nlinarith
  have h₂ : (2:ℝ) ≤ 32 * Real.exp 1 ^ 2 * (3/2) := by nlinarith
  unfold FirstOrder.cost interactionConstant
  constructor
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact mul_le_mul (le_add_of_nonneg_right (by positivity)) h₁ (by positivity) (by positivity)
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    have hl := mul_le_mul_of_nonneg_right h₂
      (show 0 ≤ (d : ℝ) ^ 2 * L ^ 2 by positivity)
    linarith only [hl]

/-- The comparison by the particle method uses a common larger exponent. -/
theorem growth_le (κ : KernelDistribution d) (hτ : 0 < τ) (hL : 1 ≤ G / b) :
    growth κ τ (G / b) ≤ FirstOrder.quadraticGrowth κ τ b G := by
  let L := G / b
  let K := 4 * kernelNorm κ
  have hl : 0 ≤ L := zero_le_one.trans hL
  have hk : 0 ≤ K := mul_nonneg (by norm_num) (kernelNorm_nonneg _)
  have hg := FirstOrder.cost_nonneg d (half_pos hτ) L
  change _ ≤ FirstOrder.cost d (τ / 2) L * (K + K ^ 2)
  by_cases hd : d = 0
  · rw [growth,Nat.cast_eq_zero.mpr hd,zero_mul]
    exact mul_nonneg hg (add_nonneg hk (sq_nonneg _))
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
  have ha : coefficient κ L ≤ d * L * K := by
    calc
      _ ≤ d * L * negativeNorm (kernelDiv κ) + d * L * negativeNorm κ :=
        add_le_add (le_mul_of_one_le_left (negativeNorm_nonneg _) (one_le_mul_of_one_le_of_one_le
          hd' hL)) le_rfl
      _ = d * L * kernelNorm κ := by rw [kernelNorm,mul_add,add_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (kernelNorm_nonneg _) (by norm_num)) (by positivity)
  obtain ⟨h₁,h₂⟩ := cost_bounds d hτ L
  have hc := coefficient_nonneg κ hl
  have hu : (d : ℝ) * (coefficient κ L ^ 2 / τ) ≤ FirstOrder.cost d (τ / 2) L * K ^ 2 := by
    calc
      _ ≤ (d : ℝ) * ((d * L * K) ^ 2 / τ) := by gcongr
      _ = (d * L ^ 2 / (τ / 2) * (d * d : ℝ)) * (1/2) * K ^ 2 := by
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)
  have hv : (d : ℝ) * (2 * L * coefficient κ L) ≤ FirstOrder.cost d (τ / 2) L * K := by
    calc
      _ ≤ (d : ℝ) * (2 * L * (d * L * K)) := by gcongr
      _ = 2 * (d : ℝ) ^ 2 * L ^ 2 * K := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₂ hk
  rw [growth,mul_add,mul_add,add_comm]
  exact add_le_add hv hu

theorem viscosity_le (d : ℕ) (σ L : ℝ) (hτ : 0 < τ) :
    d * viscosityRate σ τ L ≤ viscosityRate σ τ (d * L) := by
  have hd : (d : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) d
  have he := mul_le_mul_of_nonneg_right hd (viscosityRate_nonneg σ L hτ)
  refine he.trans_eq ?_
  unfold viscosityRate
  ring

end RelativeFlow

end JabinWang
