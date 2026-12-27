import JabinWang.ProjectionOrder
import JabinWang.CyclicMarginal
import Mathlib.Data.Nat.Choose.Cast

/-!
# Projection energies of an exchangeable square-integrable function
-/

namespace JabinWang
namespace CoordinateProjection

open MeasureTheory Finset
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {N k : ℕ} {μ : Measure X} [IsProbabilityMeasure μ]
  {f g : (Fin N → X) → ℝ}

theorem relabel (hf : ExchangeableDensity μ f) (e : Equiv.Perm (Fin N))
    {S T : Finset (Fin N)} (he : ∀ a, e a ∈ T ↔ a ∈ S) :
    energy μ f S = energy μ f T := by
  have hm := (measurePreserving_piCongrLeft (fun _ : Fin N => μ) e).symm
  have eq (x y : Fin N → X) :
      mix S (x ∘ e) (y ∘ e) = mix T x y ∘ e := by
    ext i
    simp [mix, he i]
  have ha := (preserves μ T).quasiMeasurePreserving.ae (hf e)
  have hb : (fun x => keep μ S f (x ∘ e)) =ᵐ[law μ N] keep μ T f := by
    filter_upwards [Measure.ae_ae_of_ae_prod ha] with x hx
    refine (hm.integral_comp' (fun y => f (mix S (x ∘ e) y))).symm.trans ?_
    change (∫ y, f (mix S (x ∘ e) (y ∘ e)) ∂law μ N) = _
    simp_rw [eq]
    exact integral_congr_ae hx
  exact (hm.integral_comp' (fun x => keep μ S f x ^ 2)).symm.trans
    (integral_congr_ae (hb.pow_const 2))

theorem erase_eq (hf : ExchangeableDensity μ f)
    {i j : Fin N} {S : Finset (Fin N)} (hi : i ∈ S) (hj : j ∈ S) :
    energy μ f (S.erase i) = energy μ f (S.erase j) := by
  refine relabel hf (Equiv.swap i j) (fun a => ?_)
  by_cases ha : a = i
  · subst a
    simp
  by_cases hb : a = j
  · subst a
    simp [ha,hi,hj,Ne.symm ha]
  simp [Equiv.swap_apply_of_ne_of_ne ha hb, ha, hb]

theorem loss (hex : ExchangeableDensity μ f) (hf : Measurable f) (hi : MemLp f 2 (law μ N))
    (r : ℕ) (hz : ∀ A, A.card < r → energy μ f A = 0)
    {S : Finset (Fin N)} {i : Fin N} (hs : i ∈ S) :
    S.card * energy μ f (S.erase i) ≤ ((S.card : ℝ) - r) * energy μ f S := by
  have h := sum_loss hf hi S r (fun A _ => hz A)
  have he := sum_congr (s₁ := S) (s₂ := S) rfl (fun j hj =>
    congrArg (energy μ f S - ·) (erase_eq hex hj hs))
  rw [he, sum_const, nsmul_eq_mul] at h
  linarith

private theorem step_choose {n r : ℕ} {a b : ℝ} (hr : r ≤ n)
    (h : ((n : ℝ)+1) * a ≤ ((n:ℝ)+1-r) * b) :
    ((n+1).choose r : ℝ) * a ≤ (n.choose r : ℝ) * b := by
  have e : (n.choose r : ℝ) * ((n:ℝ)+1) =
      ((n+1).choose r : ℝ) * ((n:ℝ)+1-r) := by
    have he := congrArg (fun m : ℕ => (m : ℝ)) (Nat.choose_mul_succ_eq n r)
    simpa only [Nat.cast_mul, Nat.cast_sub (show r ≤ n + 1 by omega),
      Nat.cast_add, Nat.cast_one] using he
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (n:ℝ)+1)).mp
  calc
    _ = ((n+1).choose r : ℝ) * (((n:ℝ)+1) * a) := by ring
    _ ≤ ((n+1).choose r : ℝ) * (((n:ℝ)+1-r) * b) :=
      mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ = _ := by rw [← mul_assoc, ← e]; ring

/-- The sharp binomial factor applies to every order r of cancellation,
including r = 0 and the case of fewer than r observed coordinates. -/
theorem binomial_bound (hex : ExchangeableDensity μ f) (hf : Measurable f)
    (hi : MemLp f 2 (law μ N)) (r : ℕ) (hz : ∀ A, A.card < r → energy μ f A = 0)
    (S : Finset (Fin N)) :
    (N.choose r : ℝ) * energy μ f S ≤ (S.card.choose r : ℝ) * energy μ f univ := by
  refine strongDownwardInductionOn S (n := N) ?_ (card_finset_fin_le _)
  intro A ih _
  by_cases hr : A.card < r
  · rw [hz A hr, Nat.choose_eq_zero_of_lt hr, Nat.cast_zero, zero_mul, mul_zero]
  by_cases ha : A = univ
  · simp [ha]
  obtain ⟨i,_,hi'⟩ := exists_of_ssubset (ssubset_univ_iff.mpr ha)
  have hs := ih (card_finset_fin_le _) (ssubset_insert hi')
  have hd := loss hex hf hi r hz (mem_insert_self i A)
  rw [card_insert_of_notMem hi', erase_insert hi', Nat.cast_add, Nat.cast_one] at hd
  rw [card_insert_of_notMem hi'] at hs
  have he := step_choose (le_of_not_gt hr) hd
  have hp : 0 < ((A.card + 1).choose r : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  apply (mul_le_mul_iff_right₀ hp).mp
  calc
    _ = (N.choose r : ℝ) * (((A.card + 1).choose r : ℝ) * energy μ f A) := by ring
    _ ≤ (N.choose r : ℝ) * ((A.card.choose r : ℝ) * energy μ f (insert i A)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = (A.card.choose r : ℝ) * ((N.choose r : ℝ) * energy μ f (insert i A)) := by ring
    _ ≤ (A.card.choose r : ℝ) * (((A.card + 1).choose r : ℝ) * energy μ f univ) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

end CoordinateProjection

end JabinWang
