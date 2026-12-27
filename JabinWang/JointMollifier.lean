import JabinWang.JointConvolution
import JabinWang.TorusMollifier
import JabinWang.CellShift

/-!
# A nonnegative product mollifier on the configuration torus
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

noncomputable def bump (N d n : ℕ) : Config N d → ℝ :=
  productDensity N (torusMollifier d n)

theorem bump_test (N d n : ℕ) : JointPeriodicTest (bump N d n) := by
  have h : ∀ S : Finset (Fin N), JointPeriodicTest (fun x : Config N d =>
      ∏ i ∈ S, torusMollifier d n (x i)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using (JointPeriodicTest.const (N := N) (d := d) 1)
    | @insert i S hi ih =>
      simp only [Finset.prod_insert hi]
      have hm := torusMollifier_test d n
      exact JointPeriodicTest.mul (joint_of_periodic
        (hm.1.comp (contDiff_apply ℝ (Cell d) i)) (fun a x => hm.2 (a i) (x i))) ih
  exact h Finset.univ

theorem bump_nonneg (n : ℕ) (x : Config N d) : 0 ≤ bump N d n x :=
  productDensity_nonneg N (fun _ => tsum_nonneg fun _ =>
    (smallBump (Cell d) n).nonneg_normed _) x

theorem bump_even (n : ℕ) (x : Config N d) : bump N d n (-x) = bump N d n x := by
  simp only [bump, productDensity, Pi.neg_apply, torusMollifier_neg]

theorem torus_mass (d n : ℕ) : (∫ x, torusMollifier d n x ∂torusVolume d) = 1 := by
  let B := smallBump (Cell d) n
  have he := periodized_pairing (ψ := B.normed volume) B.contDiff_normed B.hasCompactSupport_normed
    (fun _ => 1) (fun _ _ => rfl) (integrable_const _)
  simp only [one_mul,B.integral_normed] at he
  exact he.symm

theorem bump_mass (n : ℕ) (x : Config N d) :
    (∫ y, bump N d n (x - y) ∂base N d) = 1 := by
  let f := fun (i : Fin N) (y : Cell d) => torusMollifier d n (x i - y)
  refine (integral_fin_nat_prod_eq_prod (μ := fun _ : Fin N => torusVolume d) f).trans ?_
  exact Finset.prod_eq_one fun i _ =>
    (integral_cell_sub (torusMollifier_test d n).2 (x i)).trans (torus_mass d n)

theorem bump_mass' (n : ℕ) (y : Config N d) :
    (∫ x, bump N d n (x - y) ∂base N d) = 1 := by
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) (bump_mass n y)
  exact (bump_even n (x-y)).symm.trans (by rw [neg_sub])

theorem convolve_one (n : ℕ) :
    convolve (bump N d n) (fun _ => 1) = fun _ => 1 := by
  funext x
  simp only [convolve, one_mul, bump_mass]

private theorem torus_support (n : ℕ) (x : Cell d) (hx : torusMollifier d n x ≠ 0) :
    ∃ a : Fin d → ℤ, ‖x + fun j => (a j:ℝ)‖ < (smallBump (Cell d) n).rOut := by
  let B := smallBump (Cell d) n
  by_contra h
  apply hx
  unfold torusMollifier periodized
  refine Eq.trans (tsum_congr ?_) (show (∑' _ : Fin d → ℤ, (0:ℝ)) = 0 from tsum_zero)
  intro a
  by_contra ha
  have ht : x + (fun j => (a j:ℝ)) ∈ Function.support (B.normed volume) := ha
  rw [B.support_normed_eq, Metric.mem_ball, dist_zero_right] at ht
  exact h ⟨a,ht⟩

theorem bump_support (n : ℕ) (x : Config N d) (hx : bump N d n x ≠ 0) :
    ∃ a : Fin N → Fin d → ℤ,
      ‖x + fun i j => (a i j:ℝ)‖ < (smallBump (Cell d) n).rOut := by
  unfold bump productDensity at hx
  have h (i) := torus_support n (x i) (Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ _))
  choose a ha using h
  exact ⟨a,(pi_norm_lt_iff (smallBump (Cell d) n).rOut_pos).mpr ha⟩

end PeriodicFlow

end JabinWang
