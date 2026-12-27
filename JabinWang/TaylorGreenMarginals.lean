import JabinWang.ProductAffinity
import JabinWang.TaylorGreenRates

/-!
# Separating the matching and target marginals in Taylor–Green flow
-/

namespace JabinWang
namespace TaylorGreen

open MeasureTheory Set Filter Fluid SquareGreen
open Waves (k k_pos)
open scoped ContDiff Topology

noncomputable section

variable {σ T t : ℝ}


open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ν : ℕ → ℝ} {q : ∀ N : ℕ, ℝ → (Fin N → Cell 2) → ℝ}

variable (e : OrthonormalBasis (Fin 2) ℝ E) (hT : 0 < T) (hσ : 0 ≤ σ)
  (hq : ∀ N, 0 < N → ProductLaw (q N) e (density σ 0) circulation (ν N) T)

variable {m : ℕ → ℕ} (hp : ∀ᶠ N in atTop, 0 < m N)
  (hm : Tendsto (fun N => (m N : ℝ) / N) atTop (𝓝 0))

def finalError {N : ℕ} (ρ : ℝ → (Fin N → Cell 2) → ℝ) (m : ℕ) (σ T : ℝ) :=
  marginalError (torusVolume 2) m (ρ T) (density σ T)

def signalCost (m : ℕ) (σ τ T : ℝ) := m * (signal τ T - signal σ T) ^ 2 / 8

theorem signalCost_nonneg (m : ℕ) (σ τ T : ℝ) : 0 ≤ signalCost m σ τ T := by
  unfold signalCost
  positivity

include hm in
theorem labels_available : ∀ᶠ N in atTop, m N ≤ N := by
  filter_upwards [hm.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop 0] with n hn hn'
  have hl : (m n : ℝ) / n < 1 := hn
  have h := (div_lt_one (Nat.cast_pos.mpr hn')).mp hl
  exact_mod_cast h.le

include hT in
theorem finalError_le {N : ℕ} (ρ : ℝ → (Fin N → Cell 2) → ℝ) (m : ℕ) (σ : ℝ) :
    finalError ρ m σ T ≤ intervalMarginalError m ρ (density σ) T :=
  le_iSup₂_of_le T (right_mem_Icc.mpr hT.le) le_rfl

include hσ hq in
theorem uniform_le_two (N : ℕ) (hN : 0 < N) (m : ℕ) :
    intervalMarginalError m (q N) (density σ) T ≤ 2 := by
  have h := hq N hN
  exact iSup₂_le fun t ht => marginalError_le_two _ (ae_of_all _ (h.limit.nonneg t))
    (h.limit.mass t ht) (fun x => (by norm_num : (0 : ℝ) ≤ 1/2).trans (bounds hσ ht.1 x).1)
    (mass _ _)

include hT hσ hq in
theorem separated_labels (N : ℕ) (hN : 0 < N) (m : ℕ) (hm : m ≤ N) :
    ENNReal.ofReal (2 * (1 - Real.exp (-signalCost m σ (ν N) T))) ≤
      finalError (q N) m σ T + finalError (q N) m (ν N) T := by
  have h := hq N hN
  have hb {τ : ℝ} (ht : 0 ≤ τ) (x : Cell 2) : 0 ≤ density τ T x :=
    (by norm_num : (0 : ℝ) ≤ 1/2).trans (bounds ht hT.le x).1
  have hg := tensor_separation m (hb h.positive.le) (hb hσ)
    (mass _ _) (mass _ _) mode_test.1.continuous.measurable mode_bound
  dsimp only at hg
  rw [expectation,expectation] at hg
  exact hg.trans (productDistance_le_marginalErrors hm
    (h.limit.mass T (right_mem_Icc.mpr hT.le)) (mass _ _) (mass _ _))

include hT hq hp hm in
theorem matching_marginals :
    Tendsto (fun N => finalError (q N) (m N) (ν N) T) atTop (𝓝 0) := by
  obtain ⟨L,hL,h⟩ := matching_laws e
  let C := Real.exp (L * T) - 1
  have hc : 0 ≤ C := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hL hT.le))
  have hu : Tendsto (fun N => ENNReal.ofReal (Real.sqrt (2 * C * ((m N : ℝ) / N))))
      atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (hm.const_mul (2 * C)).sqrt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => zero_le _) ?_
  filter_upwards [hp,eventually_gt_atTop 0] with n hn hN
  have hl := hq n hN
  rw [initial_eq σ (ν n)] at hl
  have hk := (h T hT _ hl.positive n hN).2 _ hl
  have he := hl.estimates hN (reference hl.positive.le T) (by norm_num) hc (δ := 1 / n)
    le_rfl (by rw [mul_one_div]; exact hk)
  refine (finalError_le hT _ _ _).trans ((he.marginal _ hn).trans_eq ?_)
  congr 2
  ring

end

end TaylorGreen

end JabinWang
