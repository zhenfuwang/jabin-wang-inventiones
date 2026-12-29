import JabinWang.JFA.ScoreMoments

/-!
# Propositions 3 and 4 of Jabin and Wang (2016)

For the high orders, use an exponential tilt of the sum of the independent
row bounds. Choosing the tilt so the geometric ratio is 2/5 gives the
constant 5 e² from Proposition 4, without a Stirling asymptotic.
-/

namespace JabinWang.JFA

open MeasureTheory Finset

noncomputable section

variable {Z X V : Type*} [MeasurableSpace Z] [MeasurableSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {μ : Measure Z} [IsProbabilityMeasure μ] {π : Z → X} {K : X → X → V} {S : Z → V}
  {M A : ℝ} {N k : ℕ}

def evenTerm (μ : Measure Z) (π : Z → X) (K : X → X → V) (S : Z → V) (N k : ℕ) : ℝ :=
  (∫ z, |remainder μ π K S z| ^ (2*k) ∂iid μ N) / (2*k).factorial

def tailRatio (M A : ℝ) := 5 * Real.exp 1 ^ 2 * M * A

variable [MeasurableSpace V] (hK : BoundedForce K M)

include hK

theorem remainder_le (hn : 0 < N) (z : Fin N → Z) :
    |remainder μ π K S z| ≤ ∑ i, 2 * M * ‖S (z i)‖ := by
  rw [remainder, meanInteraction, pairSum, abs_div, Nat.abs_cast]
  rw [div_le_iff₀ (Nat.cast_pos.mpr hn : (0:ℝ) < N), sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun j _ =>
    hK.fluctuation_le (μ := μ) π S (z i) (z j))).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

variable [BorelSpace V] [SecondCountableTopology V] [CompleteSpace V]
  (hs : VelocityScore μ π S) (hl : LpGrowth μ (fun z => ‖S z‖) A)
  (ha : 0 ≤ A) (hn : 0 < N)

include hs hl ha hn

/-- The small-order sum, with the k = 0 term split off. -/
theorem proposition3 :
    (∑ k ∈ range (N / 3 + 1), evenTerm μ π K S N k) ≤
      1 + 2 * ∑ j ∈ range (N / 3), (j + 1 : ℝ) * ratio M A ^ (2 * (j+1)) := by
  rw [sum_range_succ', show evenTerm μ π K S N 0 = 1 by simp [evenTerm,iid],
    add_comm _ (1:ℝ), mul_sum]
  refine add_le_add le_rfl (sum_le_sum fun j _ => ?_)
  have he := remainder_even_moment hK hs hl ha hn (j+1)
  rw [← pow_mul] at he
  refine he.trans ?_
  rw [← mul_assoc]
  exact le_mul_of_one_le_left ((even_two_mul _).pow_nonneg _)
    (by linarith [Nat.cast_nonneg (α := ℝ) j])

/-- The large-order estimate is termwise and does not require smallness. -/
theorem high_order (hk : N < 3*k) :
    evenTerm μ π K S N k ≤ tailRatio M A ^ (2*k) := by
  have hm := hK.nonneg
  have hma : 0 ≤ M * A := mul_nonneg hm ha
  rcases hma.eq_or_lt with hz|hp
  · have hu := remainder_even_moment hK hs hl ha hn k
    have he : ratio M A = tailRatio M A := by
      unfold ratio tailRatio
      rw [mul_assoc _ M A, mul_assoc _ M A, ← hz, mul_zero, mul_zero]
    rwa [← pow_mul, he] at hu
  let D := 5 * Real.exp 1 * M * A
  have hd : 0 < D := by
    unfold D
    rw [mul_assoc _ M A]
    positivity
  let f (z : Z) := 2 * M * ‖S z‖
  have h2 : 0 ≤ 2 * M := by positivity
  have hsmall : D⁻¹ * (Real.exp 1 * (2 * M * A)) = 2/5 := by
    rw [← div_eq_inv_mul, div_eq_iff hd.ne']
    unfold D
    ring
  obtain ⟨hi,he⟩ := (hl.const_mul h2).integrable_exp_le (hs.measurable.norm.const_mul _)
    (fun z => mul_nonneg h2 (norm_nonneg _)) (mul_nonneg h2 ha) (inv_nonneg.mpr hd.le)
    (by rw [hsmall]; norm_num)
  let g (z : Z) := Real.exp (D⁻¹ * f z)
  have hg : (∫ z, g z ∂μ) ≤ Real.exp (2/3) := by
    refine he.trans (le_trans ?_ (Real.add_one_le_exp (2/3)))
    rw [hsmall]; norm_num
  have hig : Integrable (fun z => ∏ i : Fin N, g (z i)) (iid μ N) :=
    Integrable.fintype_prod (f := fun _ => g) (fun _ => hi)
  have hu : (∫ z, ∏ i, g (z i) ∂iid μ N) ≤ Real.exp 1 ^ (2*k) := by
    rw [iid, integral_fintype_prod_eq_prod (fun _ : Fin N => g), prod_const,
      card_univ,Fintype.card_fin]
    refine (pow_le_pow_left₀ (integral_nonneg fun z => (Real.exp_pos _).le) hg N).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp, Nat.cast_mul, Nat.cast_ofNat]
    have : (N : ℝ) < 3 * k := by exact_mod_cast hk
    linarith
  have hb (z : Fin N → Z) : (D⁻¹ * |remainder μ π K S z|) ^ (2*k) /
      (2*k).factorial ≤ ∏ i, g (z i) := by
    refine (Real.pow_div_factorial_le_exp _ (by positivity) _).trans ?_
    unfold g
    rw [← Real.exp_sum, ← Finset.mul_sum, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (remainder_le hK hn z) (by positivity)
  have hv := (integral_mono_of_nonneg
    (ae_of_all (iid μ N) fun z => div_nonneg
      (pow_nonneg (mul_nonneg (inv_nonneg.mpr hd.le) (abs_nonneg (remainder μ π K S z))) (2*k))
      (Nat.cast_nonneg (α := ℝ) (2*k).factorial)) hig (ae_of_all _ hb)).trans hu
  simp only [mul_pow, inv_pow, integral_div, integral_const_mul, mul_div_assoc] at hv
  have hr : tailRatio M A = D * Real.exp 1 := by unfold tailRatio D; ring
  rw [hr, mul_pow]
  exact (inv_mul_le_iff₀ (pow_pos hd _)).mp hv

/-- The convergent tail starting strictly above floor(N/3). -/
theorem proposition4 (hsmall : tailRatio M A < 1) :
    let j := N / 3 + 1
    Summable (fun i => evenTerm μ π K S N (i+j)) ∧
    (∑' i : ℕ, evenTerm μ π K S N (i+j)) ≤
      ∑' i : ℕ, tailRatio M A ^ (2 * (i+j)) := by
  let j := N / 3 + 1
  have hm := hK.nonneg
  have hb : 0 ≤ tailRatio M A := by unfold tailRatio; positivity
  have hg : Summable (fun i : ℕ => tailRatio M A ^ (2 * (i+j))) := by
    apply (summable_nat_add_iff (f := fun i => tailRatio M A ^ (2*i)) j).mpr
    simp_rw [pow_mul]
    exact summable_geometric_of_lt_one (sq_nonneg _) (by nlinarith)
  have hle (i : ℕ) := high_order hK hs hl ha hn (k := i+j) (by unfold j; omega)
  have ht := Summable.of_nonneg_of_le (fun i => div_nonneg
    (integral_nonneg fun z => pow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _)) hle hg
  exact ⟨ht,ht.tsum_le_tsum hle hg⟩

end
end JabinWang.JFA
