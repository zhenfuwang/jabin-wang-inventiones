import JabinWang.PeriodicMidpoint

/-!
# Linear balances and the entropy cost of mixing solutions
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

variable {k g : Config N d → ℝ}

variable {C D : ℝ → Axis N d → ℝ} {μ : ℝ → Config N d → ℝ}
  {B ε : ℝ}

/-- Jensen–Shannon divergence, using natural logarithms. -/
noncomputable def jensenShannon (p q : Config N d → ℝ) :=
  (entropyIntegral p + entropyIntegral q)/2 - entropyIntegral (halfSum p q)

namespace Budget

variable (h : Budget ρ C T) (h' : Budget μ D T)
include h h'

theorem average_trace (hf : JointPeriodicTest φ) :
    ContinuousOn (fun s => ∫ x, blend ρ μ s x * φ x ∂base N d) (Ico 0 T) :=
  (((h.localTrace φ hf).add (h'.localTrace φ hf)).div_const 2).congr fun _ hs =>
    halfSum_test (h.integrable (Ico_subset_Icc_self hs)) (h'.integrable (Ico_subset_Icc_self hs)) hf

theorem average (ht : 0 ≤ T) : Budget (blend ρ μ) (blend C D) T := by
  have hT := right_mem_Icc.mpr ht
  refine ⟨fun s hs x => div_nonneg (add_nonneg (h.nonneg s hs x)
    (h'.nonneg s hs x)) (by norm_num),fun s hs => halfSum_mass (h.mass s hs) (h'.mass s hs),
    fun _ hf => h.average_trace h' hf,
    fun s hs => ((h.measurable s hs).add (h'.measurable s hs)).div_const 2,
    (halfSum_entropy (h.terminal ht) (h'.terminal ht) (h.measurable T hT) (h'.measurable T hT)
      (h.nonneg T hT) (h'.nonneg T hT)).1,?_,?_⟩
  · filter_upwards [h.bound,h'.bound,ae_restrict_mem measurableSet_Icc] with s hs hs' st
    exact fun a => (hs a).average (hs' a) (h.integrable st) (h'.integrable st)
  · simp only [blend,halfSum,← Finset.sum_div,Finset.sum_add_distrib]
    exact (h.cost.add h'.cost).div_const 2

theorem average_pairing (ht : t ∈ Icc 0 T) (hf : JointPeriodicTest φ) :
    (∫ s in (0:ℝ)..t, ∫ x, blend ρ μ s x * φ x ∂base N d) =
      ((∫ s in (0:ℝ)..t, ∫ x, ρ s x * φ x ∂base N d) +
        ∫ s in (0:ℝ)..t, ∫ x, μ s x * φ x ∂base N d)/2 := by
  have hs : uIcc 0 t ⊆ Icc 0 T := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  rw [← intervalIntegral.integral_add (h.localTrace.integrable h.nonneg h.mass ht hf)
    (h'.localTrace.integrable h'.nonneg h'.mass ht hf),← intervalIntegral.integral_div]
  exact intervalIntegral.integral_congr fun _ hi =>
    halfSum_test (h.integrable (hs hi)) (h'.integrable (hs hi)) hf

theorem average_balance (hb : ∀ a, JointPeriodicTest (b a)) (hf : JointPeriodicTest φ)
    (he : BalanceOn ρ b σ T φ) (he' : BalanceOn μ b σ T φ) :
    BalanceOn (blend ρ μ) b σ T φ := by
  intro t ht
  have h₀ := left_mem_Icc.mpr (ht.1.trans ht.2)
  rw [h.average_pairing h' ht (generator_test hb σ hf)]
  unfold blend
  rw [halfSum_test (h.integrable ht) (h'.integrable ht) hf,
    halfSum_test (h.integrable h₀) (h'.integrable h₀) hf,he t ht,he' t ht]
  ring

theorem average_tested (hb : ∀ a, JointPeriodicTest (b a)) (hk : Averaging k)
    (he : Tested ρ b σ T k) (he' : Tested μ b σ T k) :
    Tested (blend ρ μ) b σ T k :=
  fun x => h.average_balance h' hb (hk.test.reflect x) (he x) (he' x)

theorem average_identity (ht : 0 ≤ T) (hb : ∀ a, JointPeriodicTest (b a)) (σ : ℝ) :
    production (blend ρ μ) b σ T (blend C D) =
      (production ρ b σ T C + production μ b σ T D)/2 - jensenShannon (ρ T) (μ T) := by
  unfold production work
  rw [h.average_pairing h' (right_mem_Icc.mpr ht) (divergence_test hb)]
  simp only [blend,halfSum,← Finset.sum_div,Finset.sum_add_distrib,
    intervalIntegral.integral_div,intervalIntegral.integral_add h.cost h'.cost]
  unfold jensenShannon
  ring

theorem average_production (ht : 0 ≤ T) (hb : ∀ a, JointPeriodicTest (b a)) (σ : ℝ) :
    production (blend ρ μ) b σ T (blend C D) ≤
      (production ρ b σ T C + production μ b σ T D)/2 -
        (∫ x, ‖(ρ T - μ T) x‖ ∂base N d)^2 / 8 := by
  have hT := right_mem_Icc.mpr ht
  have hu := (halfSum_entropy (h.terminal ht) (h'.terminal ht)
    (h.measurable T hT) (h'.measurable T hT) (h.nonneg T hT) (h'.nonneg T hT)).2
  rw [h.average_identity h' ht hb σ,jensenShannon]
  linarith only [hu]

end Budget

end PeriodicFlow

end JabinWang
