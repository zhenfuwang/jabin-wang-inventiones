import JabinWang.SharpEmpirical
import JabinWang.SharpRow
import JabinWang.SignCritical
import JabinWang.SignSubcritical

/-!
# Necessary and sufficient uniform constants for Proposition 3 and Theorem 3
-/

namespace JabinWang
open MeasureTheory InformationTheory Real Filter Set
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {φ : X → ℝ} {a b B C : ℝ} {N : ℕ}

/-- Uniformity is over all positive sample sizes and all admissible
one-site tests, for a fixed sampling law. -/
def EmpiricalSquareBound (μ : Measure X) (b C : ℝ) : Prop :=
  ∀ N : ℕ, 0 < N → ∀ f : X → ℝ, Measurable f → (∀ᵐ x ∂μ, |f x| ≤ 1) →
    (∫ x : Fin N → X, exp (b * N * empiricalGap μ f x ^ 2) ∂Measure.pi fun _ => μ) ≤ C

/-- Uniformity in (22) includes every choice of the distinguished label. -/
def RowSquareBound (μ : Measure X) (B C : ℝ) : Prop :=
  ∀ N : ℕ, ∀ i : Fin N, ∀ ψ : X → X → ℝ, Measurable (Function.uncurry ψ) →
    (∀ᵐ z ∂μ.prod μ, |ψ z.1 z.2| ≤ B) → (∀ᵐ x ∂μ, |ψ x x| ≤ B) →
    (∀ᵐ z ∂μ, ∫ y, ψ z y ∂μ = 0) →
    (∫ x, exp (interactionEnergy ψ i x) ∂Measure.pi fun _ => μ) ≤ C

namespace FairSign

theorem partition_bound_iff (h : FairSign μ φ) (hb : 0 ≤ b) :
    (∀ N, 0 < N → partitionFunction μ (rankInteraction b φ) N ≤ C) ↔
      b < 1 / 2 ∧ 1 / √(1 - 2 * b) ≤ C := by
  constructor
  · intro hu
    have hs : b < 1 / 2 := by
      by_contra! hn
      have ht := (h.partition_unbounded hn).eventually (eventually_gt_atTop C)
      obtain ⟨n,hp,hlt⟩ := ((eventually_gt_atTop 0).and ht).exists
      exact hlt.not_ge (hu n hp)
    exact ⟨hs,le_of_tendsto (h.partition_subcritical hb hs) ((eventually_gt_atTop 0).mono hu)⟩
  · rintro ⟨hs,hle⟩ N hN
    exact (h.partition_subcritical_le hb hs hN).trans hle

omit [IsProbabilityMeasure μ] in
theorem empirical_partition (h : FairSign μ φ) (b : ℝ) (hN : 0 < N) :
    (∫ x : Fin N → X, exp (b * N * empiricalGap μ φ x ^ 2) ∂Measure.pi fun _ => μ) =
      partitionFunction μ (rankInteraction b φ) N := by
  have hn : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  rw [partitionFunction_eq hN (h.rank_measurable b)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [meanInteraction_rank,empiricalGap,integral_empirical x h.measurable,h.mean,sub_zero]
  unfold tensorSum
  congr 1
  field_simp

omit [IsProbabilityMeasure μ] in
theorem row_partition (h : FairSign μ φ) (B : ℝ) (i : Fin N) :
    (∫ x, exp (interactionEnergy (fun _ y => B * φ y) i x) ∂Measure.pi fun _ => μ) =
      partitionFunction μ (rankInteraction (B ^ 2) φ) N := by
  rw [partitionFunction_eq i.pos (h.rank_measurable _)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [meanInteraction_rank,interactionEnergy,tensorSum,← Finset.mul_sum,mul_pow]
  congr 1
  ring

theorem empirical_bound_iff (h : FairSign μ φ) (hb : 0 ≤ b) :
    EmpiricalSquareBound μ b C ↔ b < 1 / 2 ∧ 1 / √(1 - 2 * b) ≤ C := by
  constructor
  · intro hu
    apply (h.partition_bound_iff hb).mp
    intro N hN
    rw [← h.empirical_partition b hN]
    exact hu N hN φ h.measurable (ae_of_all _ fun x => (h.abs_eq x).le)
  · rintro ⟨hs,hle⟩ N hN f hm hf
    exact (proposition3_subcritical hN hm hf hb hs).2.trans hle

theorem row_bound_iff (h : FairSign μ φ) (hB : 0 ≤ B) :
    RowSquareBound μ B C ↔ 2 * B ^ 2 < 1 ∧ 1 / √(1 - 2 * B ^ 2) ≤ C := by
  constructor
  · intro hu
    have hb : ∀ N, 0 < N → partitionFunction μ (rankInteraction (B ^ 2) φ) N ≤ C := by
      intro N hN
      let i : Fin N := ⟨0,hN⟩
      rw [← h.row_partition B i]
      have hbound (y) : |B * φ y| ≤ B := by rw [abs_mul,h.abs_eq,mul_one,abs_of_nonneg hB]
      exact hu N i (fun _ y => B * φ y) (measurable_const.mul (h.measurable.comp measurable_snd))
        (ae_of_all _ fun z => hbound z.2) (ae_of_all _ hbound)
        (ae_of_all _ fun _ => by rw [integral_const_mul,h.mean,mul_zero])
    obtain ⟨hs,hle⟩ := (h.partition_bound_iff (sq_nonneg B)).mp hb
    exact ⟨by linarith,hle⟩
  · rintro ⟨hs,hle⟩ N i ψ hm hp hd hc
    have ht := (theorem3_subcritical hm hB hp hd hc hs i).2
    simp_rw [← interactionEnergy_eq_double_sum] at ht
    exact ht.trans hle

end FairSign

end JabinWang
