import JabinWang.SignGaussian

/-!
# Divergence of the critical and supercritical sign partition functions
-/

namespace JabinWang
open MeasureTheory InformationTheory Real Filter Set
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {φ : X → ℝ} {a b : ℝ} {N : ℕ}

/-- On a growing interval the quadratic terms cancel or leave a
nonnegative exponent. The fourth-order remainder costs at most one. -/
theorem FairSign.partition_lower (h : FairSign μ φ) (hb : 1 / 2 ≤ b)
    (hN : 0 < N) {R : ℝ} (hR : 0 ≤ R) (hs : (2 * b * R ^ 2) ^ 2 ≤ N) :
    exp (-1) * (2 * R) ≤ √π * partitionFunction μ (rankInteraction b φ) N := by
  have hb' : 0 ≤ b := by linarith
  obtain ⟨hi,he⟩ := h.partition_gaussian hN hb'
  have hl (t : ℝ) (ht : t ∈ Icc (-R) R) : exp (-1) ≤ signProfile b N t := by
    have ht' : t ^ 2 ≤ R ^ 2 := sq_le_sq' ht.1 ht.2
    have hu : (2 * b * t ^ 2) ^ 2 / N ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr hN)).mpr
        ((pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ht' (by positivity)) 2).trans hs)
    have hp := mul_nonneg (by linarith : 0 ≤ -(1 - 2 * b)) (sq_nonneg t)
    exact (Real.exp_le_exp.mpr (by linarith)).trans (signProfile_lower hb' hN t)
  have hw := setIntegral_ge_of_const_le measurableSet_Icc
    (measure_Icc_lt_top (μ := volume) (a := -R) (b := R)).ne hl hi.integrableOn
  rw [Real.volume_real_Icc_of_le (by linarith : -R ≤ R),show R - -R = 2 * R by ring] at hw
  exact hw.trans ((setIntegral_le_integral hi (ae_of_all _ fun t =>
    signProfile_nonneg b t N)).trans_eq he)

/-- The critical partition function grows at least as the fourth root
of the number of particles. -/
theorem FairSign.critical_lower (h : FairSign μ φ) (hN : 0 < N) :
    exp (-1) * (2 * √(√(N : ℝ))) ≤ √π * partitionFunction μ (rankInteraction (1 / 2) φ) N := by
  apply h.partition_lower le_rfl hN (by positivity)
  rw [Real.sq_sqrt (by positivity),show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    one_mul,Real.sq_sqrt (by positivity)]

theorem FairSign.partition_unbounded (h : FairSign μ φ) (hb : 1 / 2 ≤ b) :
    Tendsto (partitionFunction μ (rankInteraction b φ)) atTop atTop := by
  refine tendsto_atTop.2 fun L => ?_
  let R := √π * |L| / (2 * exp (-1))
  have hR : 0 ≤ R := by unfold R; positivity
  have he : exp (-1) * (2 * R) = √π * |L| := by
    unfold R
    field_simp
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop ((2 * b * R ^ 2) ^ 2))
  filter_upwards [eventually_gt_atTop 0,ht] with N hN hs
  have hu := h.partition_lower hb hN hR hs
  rw [he] at hu
  exact (le_abs_self L).trans ((mul_le_mul_iff_right₀ (by positivity : 0 < √π)).mp hu)

end JabinWang
