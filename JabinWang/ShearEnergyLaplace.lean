import JabinWang.GreenUniformStart
import JabinWang.EnergyTest

/-!
# Energy estimates from a lower bound on the negative Laplacian
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Concentration EnergyTest
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear

open Green

variable {m N : ℕ} {T σ θ s t A B C D : ℝ} {g u : Cell m → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {F H : Cell (m+1) → E} {f : Cell (m+1) → ℝ}
  {κ τ : KernelDistribution (m+1)} {K : Fin m → Cell (m+1) → ℝ}
  {p : State N m → ℝ} {ρ : ℝ → State N m → ℝ} {w : Fin N → Slab N m → E}
  {η : ℝ → ℝ} {μ : Measure (Slab N m)}


variable {a b δ r L : ℝ}

theorem test_cost_lap (hu : PeriodicTest u) :
    EnergyTest.cost u = (∫ x, u x ^ 2 ∂torusVolume m) +
      (∫ x, -lap u x * u x ∂torusVolume m) := by
  rw [EnergyTest.cost_eq hu]
  refine congrArg (_ + ·) ?_
  simp only [lap,neg_mul,Finset.sum_mul,integral_neg]
  rw [integral_finset_sum _ fun j _ => hu.integrable_mul_right
    ((hu.partial j).partial j).integrable,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(hu.partial j).parts hu j,neg_neg]
  simp only [sq]

theorem cost_le_of_lap (hu : PeriodicTest u) (hn : ∀ x, 0 ≤ u x)
    (hl : ∀ x, u x ≤ L) (hc : 0 ≤ C) (hd : ∀ x, -(C:ℝ) ≤ -lap u x) :
    EnergyTest.cost u ≤ L * ((∫ x, u x ∂torusVolume m) + C) := by
  rw [test_cost_lap hu,mul_add]
  refine add_le_add ?_ ?_
  · rw [← integral_const_mul]
    refine integral_mono (EnergyTest.square_test hu).integrable
      (hu.integrable.const_mul L) fun x => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hl x) (hn x)
  have hi := (Green.lap_integrable (torusVolume m) hu).neg
  have hj := hi.add (integrable_const C)
  have he := integral_mono (hu.integrable_mul_right hi) (hj.mul_const L) fun x => by
    change -lap u x * u x ≤ (-lap u x + C) * L
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hl x) (by linarith only [hd x]))
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hc) (hn x)
  rw [integral_mul_const,integral_add' hi (integrable_const C),integral_const,
    measureReal_univ_eq_one,one_smul] at he
  simp only [Pi.neg_apply,integral_neg,Green.lap_mean hu,neg_zero,zero_add] at he
  exact he.trans_eq (mul_comm _ _)

end Shear

end

end JabinWang
