import JabinWang.JFA.IndependentChaos

/-!
# Observing a growing number of particles

For product initial data and matching diffusion, every order j(N)
with j(N)/N tending to zero has uniform L¹ convergence. The supremum
in the marginal error includes all ordered choices of distinct labels.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section

namespace IndependentLimit
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {μ ν : Measure (Phase V)} {d N : ℕ} {e : OrthonormalBasis (Fin d) ℝ V}
    {f : Phase V → ℝ} {X G : Phase V → V} {q : ℝ → Phase V → ℝ}
    {Y : Point V → V} {S : ℝ → Phase V → V}
    {u : ∀ n : ℕ, (Fin n → Phase V) → ℝ}
    {P : ∀ n : ℕ, ℝ → (Fin n → Phase V) → ℝ}
    {U : ∀ n : ℕ, ℝ → (Fin n → Phase V) → Fin n → V}
    {K : V → V → V} {B : ∀ n : ℕ, Boundary (Fin n → Phase V)}
    {τ : ℕ → ℝ} {r σ T δ θ : ℝ}
    {R : ℝ} (h : IndependentLimit μ K e f q P U σ r T R B)

def envelope (R T : ℝ) := 2 * Real.exp (|R| * T)

theorem envelope_pos (R T : ℝ) : 0 < envelope R T := by unfold envelope; positivity

theorem upper_rate {t : ℝ} (ht : t ∈ Icc 0 T) (R : ℝ) (n : ℕ) :
    ENNReal.ofReal (2 * (Real.exp (R*t) - 1) / n) ≤ ENNReal.ofReal (envelope R T / n) := by
  have he := (mul_le_mul_of_nonneg_right (le_abs_self R) ht.1).trans
    (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _))
  apply ENNReal.ofReal_le_ofReal
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((sub_le_self _ zero_le_one).trans (Real.exp_le_exp.mpr he))
      (by norm_num : (0 : ℝ) ≤ 2)) (Nat.cast_nonneg _)

include h

omit [BorelSpace V] [FiniteDimensional ℝ V] in
theorem uniform_bound (hn : 0 < N) :
    uniformKL μ (P N) q T ≤ ENNReal.ofReal (envelope R T / N) :=
  iSup₂_le fun t ht => (h.estimate N hn t ht).trans (upper_rate ht _ _)

variable [SigmaFinite μ] (hq : DensityPath μ q T)
include hq

omit [BorelSpace V] [FiniteDimensional ℝ V] in
theorem uniform_marginal_bound (hn : 0 < N) {j : ℕ} (hj : 0 < j) :
    uniformMarginal μ j (P N) q T ≤
      ENNReal.ofReal (2 * envelope R T * ((j : ℝ) / N)) ^ (1 / 2 : ℝ) := by
  refine iSup₂_le fun t ht => (h.marginal hn ht (hq.density t ht) hj).trans
    (ENNReal.rpow_le_rpow ?_ (by norm_num))
  refine (mul_le_mul_of_nonneg_left (upper_rate ht R N)
    (by positivity : 0 ≤ (2 : ℝ≥0∞) * j)).trans_eq ?_
  rw [show 2 * envelope R T * ((j : ℝ) / N) = 2 * j * (envelope R T / N) by ring,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_natCast]
  norm_num

omit [BorelSpace V] [FiniteDimensional ℝ V] in
theorem growing {j : ℕ → ℕ} (hj : ∀ᶠ n in atTop, 0 < j n)
    (ho : Tendsto (fun n => (j n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n => uniformMarginal μ (j n) (P n) q T) atTop (𝓝 0) := by
  have hu := (ENNReal.tendsto_ofReal (ho.const_mul (2 * envelope R T))).ennrpow_const (1/2 : ℝ)
  rw [mul_zero,ENNReal.ofReal_zero,ENNReal.zero_rpow_of_pos (by norm_num)] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => zero_le _) ?_
  filter_upwards [eventually_gt_atTop 0,hj] with n hn hjn
  exact h.uniform_marginal_bound hq hn hjn

end IndependentLimit

end
end JabinWang.JFA
