import JabinWang.TaylorGreenMarginalLimit
import Mathlib.Data.Nat.Sqrt

/-!
# An Euler limit with maximal error on a growing marginal

Take the marginal order to be the integer square root of the particle
count. The particle viscosity is the inverse fourth root of that order.
The same particle laws converge to all fixed products and exhibit
maximal separation on the growing marginal. A faster viscosity decay
restores convergence even at this order.
-/

namespace JabinWang.Examples
open MeasureTheory Filter Fluid SquareGreen TaylorGreen
open scoped ENNReal Topology

noncomputable section

variable {N : ℕ} {T : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def slowViscosity (N : ℕ) := (Real.sqrt (Real.sqrt (Nat.sqrt N)))⁻¹

def fastViscosity (N : ℕ) := (Real.sqrt N)⁻¹

theorem slow_positive (N : ℕ) (hN : 0 < N) : 0 < slowViscosity N :=
  inv_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.sqrt_pos.mpr hN))))

private theorem sqrt_unbounded {f : ℕ → ℝ} (h : Tendsto f atTop atTop) :
    Tendsto (fun n => Real.sqrt (f n)) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [h.eventually (eventually_ge_atTop (b ^ 2))] with n hn
  exact Real.le_sqrt_of_sq_le hn

private theorem order_unbounded : Tendsto (fun n => (Nat.sqrt n : ℝ)) atTop atTop := by
  have h : Tendsto Nat.sqrt atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop (b*b)).mono fun _ hn => Nat.le_sqrt.mpr hn
  exact tendsto_natCast_atTop_atTop.comp h

theorem sublinear_order : Tendsto (fun N => (Nat.sqrt N : ℝ) / N) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp order_unbounded) (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h : 0 < (Nat.sqrt n : ℝ) := Nat.cast_pos.mpr (Nat.sqrt_pos.mpr hn)
  change (Nat.sqrt n : ℝ) / n ≤ (Nat.sqrt n : ℝ)⁻¹
  rw [← one_div, div_le_div_iff₀ (Nat.cast_pos.mpr hn) h, one_mul]
  exact_mod_cast Nat.sqrt_le n

theorem slow_limit : Tendsto slowViscosity atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (sqrt_unbounded (sqrt_unbounded order_unbounded))

theorem slow_gap :
    Tendsto (fun N => Nat.sqrt N * ((0 : ℝ) - slowViscosity N) ^ 2) atTop atTop := by
  refine (sqrt_unbounded order_unbounded).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h : 0 < (Nat.sqrt n : ℝ) := Nat.cast_pos.mpr (Nat.sqrt_pos.mpr hn)
  rw [zero_sub,neg_sq,slowViscosity, inv_pow, Real.sq_sqrt (Real.sqrt_nonneg _),
    ← div_eq_mul_inv, eq_div_iff (Real.sqrt_pos.mpr h).ne', ← sq,Real.sq_sqrt h.le]

private theorem order_positive : ∀ᶠ N in atTop, 0 < Nat.sqrt N :=
  (eventually_gt_atTop 0).mono fun _ hn => Nat.sqrt_pos.mpr hn

/-- At every fixed positive horizon the normalized relative entropy
vanishes uniformly, while the indicated marginal has L¹ error tending
to two already at the final time. -/
theorem euler_separation (e : OrthonormalBasis (Fin 2) ℝ E) (hT : 0 < T) :
    ∃ q : ∀ N : ℕ, ℝ → (Fin N → Cell 2) → ℝ,
      (∀ N, 0 < N → ProductLaw (q N) e (density 0 0) circulation (slowViscosity N) T) ∧
      Tendsto (uniformEntropy q 0 T) atTop (𝓝 0) ∧
      (∀ m : ℕ, 0 < m →
        Tendsto (fun N => intervalMarginalError m (q N) (density 0) T) atTop (𝓝 0)) ∧
      Tendsto (fun N => finalError (q N) (Nat.sqrt N) 0 T) atTop (𝓝 2) ∧
      Tendsto (fun N => intervalMarginalError (Nat.sqrt N) (q N) (density 0) T)
        atTop (𝓝 2) := by
  obtain ⟨C,q,_,hq,hl⟩ := joint_limit e hT le_rfl slow_positive slow_limit
  have h := hq.law
  rw [normalized_eq,particle_kernel] at h
  refine ⟨q,h,((convergence_criterion e hT le_rfl h).2.mpr slow_limit),fun m hm => ?_,
    maximal_separation e hT le_rfl h order_positive sublinear_order slow_limit slow_gap⟩
  have hu := hl.marginal (fun _ => m) (Eventually.of_forall fun _ => hm)
    (by simpa using (quadraticScale_tendsto slow_limit).const_mul (m : ℝ))
  rw [normalized_eq] at hu
  exact hu

theorem euler_recovery (e : OrthonormalBasis (Fin 2) ℝ E) (hT : 0 < T) :
    ∃ q : ∀ N : ℕ, ℝ → (Fin N → Cell 2) → ℝ,
      (∀ N, 0 < N → ProductLaw (q N) e (density 0 0) circulation (fastViscosity N) T) ∧
      Tendsto (fun N => intervalMarginalError (Nat.sqrt N) (q N) (density 0) T)
        atTop (𝓝 0) := by
  have hp (N : ℕ) (hn : 0 < N) : 0 < fastViscosity N := by
    unfold fastViscosity
    positivity
  obtain ⟨C,_,hc⟩ := approximate_all e hT
  obtain ⟨q,hq⟩ := hc fastViscosity hp
  have h := (hq 0 le_rfl).law
  rw [normalized_eq,particle_kernel] at h
  refine ⟨q,h,marginal_sufficient e hT le_rfl h order_positive sublinear_order ?_⟩
  simpa only [fastViscosity,zero_sub,neg_sq,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _),div_eq_mul_inv]
    using sublinear_order

end

end JabinWang.Examples
