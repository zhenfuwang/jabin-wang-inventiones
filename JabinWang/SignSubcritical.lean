import JabinWang.SignGaussian
import JabinWang.SignMinimum
import JabinWang.PartitionLimit
import JabinWang.TorusSlope

/-!
# The subcritical partition limit for a symmetric sign
-/

namespace JabinWang
open MeasureTheory InformationTheory Real Filter Set
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {φ : X → ℝ} {a b : ℝ} {N : ℕ}

theorem sqrt_pi_ratio (c : ℝ) :
    √(π / c) / √π = 1 / √c := by
  rw [Real.sqrt_div Real.pi_pos.le,div_right_comm,div_self (by positivity : √π ≠ 0)]

theorem FairSign.partition_subcritical_le (h : FairSign μ φ)
    (hb : 0 ≤ b) (hs : b < 1 / 2) (hN : 0 < N) :
    partitionFunction μ (rankInteraction b φ) N ≤ 1 / √(1 - 2 * b) := by
  have hc : 0 < 1 - 2 * b := by linarith
  obtain ⟨hi,he⟩ := h.partition_gaussian hN hb
  have hu := integral_mono hi (integrable_exp_neg_mul_sq hc) (signProfile_upper hb hN)
  rw [he,integral_gaussian] at hu
  rw [← sqrt_pi_ratio (1 - 2 * b),le_div_iff₀ (by positivity),mul_comm]
  exact hu

theorem FairSign.partition_subcritical (h : FairSign μ φ) (hb : 0 ≤ b) (hs : b < 1 / 2) :
    Tendsto (partitionFunction μ (rankInteraction b φ)) atTop (𝓝 (1 / √(1 - 2 * b))) := by
  have hc : 0 < 1 - 2 * b := by linarith
  have ht : Tendsto (fun N => ∫ t, signProfile b N t) atTop
      (𝓝 (∫ t : ℝ, exp (-(1 - 2 * b) * t ^ 2))) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      ?_ ?_ (integrable_exp_neg_mul_sq hc) (ae_of_all _ (signProfile_tendsto hb))
    · filter_upwards [eventually_gt_atTop 0] with N hN using
        (h.partition_gaussian hN hb).1.aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop 0] with N hN
      filter_upwards with t
      rw [Real.norm_of_nonneg (signProfile_nonneg _ _ _)]
      exact signProfile_upper hb hN t
  rw [integral_gaussian] at ht
  rw [← sqrt_pi_ratio (1 - 2 * b)]
  refine (ht.div_const (√π)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact ((congrArg (· / √π) (h.partition_gaussian hN hb).2).trans
    (mul_div_cancel_left₀ _ (by positivity : √π ≠ 0)))

theorem FairSign.partition_pairing_sum (h : FairSign μ φ) (hb : 0 ≤ b)
    (hs : 4 * exp 1 ^ 2 * b < 1) :
    HasSum (fun p : ℕ => (∑ w ∈ pairedWords p, wordIntegral μ (rankInteraction b φ) w)
      / (p.factorial : ℝ) ^ 2) (1 / √(1 - 2 * b)) := by
  have hb' : b < 1 / 2 := by
    have he := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)
    nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ he (n := 2)) hb]
  have hp : ∀ᵐ x ∂μ, ∀ y, |rankInteraction b φ x y| ≤ b :=
    ae_of_all _ fun x y => (h.rank_abs b x y).trans_le (abs_of_nonneg hb).le
  have hg : LpGrowth μ (fun _ => b) b :=
    LpGrowth.of_bound measurable_const hb fun _ => (abs_of_nonneg hb).le
  have ht := partitionFunction_tendsto (h.rank_measurable b) (h.rank_centered b) (fun _ => hb)
    hp hg hb hs
  rw [← tendsto_nhds_unique ht (h.partition_subcritical hb hb')]
  exact partitionLimit_pairings (h.rank_measurable b) (h.rank_centered b)
    (fun _ => hb) hp hg hb hs

end JabinWang
