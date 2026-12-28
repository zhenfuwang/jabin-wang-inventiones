import JabinWang.ShearInverseBound
import JabinWang.ShearBarrierGradient
import JabinWang.ShearTransverseEnvelope

/-!
# Initial barriers with first and second derivatives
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

variable {a b r δ : ℝ}

theorem barrier_slope_bound (hδ : 0 < δ) (hr : 0 ≤ r)
    {y : Cell m} (hy : y ∈ testCell m) (hp : 0 < radius y) :
    Green.slope (barrier δ r) y ≤ m * (r * gradientFactor m) * power (2*r+1) y := by
  unfold Green.slope
  refine (Finset.sum_le_sum (s := Finset.univ)
    (g := fun _ => r * gradientFactor m * power (2*r+1) y) (fun i _ => ?_)).trans_eq ?_
  · exact (Real.norm_eq_abs _).symm.le.trans (barrier_partial_bound hδ hr i hy hp)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- For pure transport the barrier only costs one power of the
inverse distance. With diffusion it costs two. -/
theorem barrier_upper_power (hC : 0 ≤ C) (hr : 0 ≤ r)
    (ha : 2*r+1 ≤ a) (hd : σ = 0 ∨ 2*(r+1) ≤ a ∧ 2*(r+1) ≤ m) :
    ∃ D : ℝ, ∀ δ : ℝ, 0 < δ → ∀ y ∈ testCell m, 0 < radius y →
      Green.upper |σ| C (barrier δ r) y ≤ D * power a y := by
  let X := (m:ℝ) * (r * gradientFactor m)
  let L := k ^ 2 * r * (m + r + 1)
  have hx : 0 ≤ X := by unfold X gradientFactor; positivity
  have hl : 0 ≤ L := by unfold L; positivity
  refine ⟨|σ| * L + C * (X + 1),fun δ hδ y hy hp => ?_⟩
  have hv := (barrier_le hδ.le hr hy hp).trans (power_mono hp (show 2*r ≤ a by linarith))
  have hu := (barrier_slope_bound hδ hr hy hp).trans
    (mul_le_mul_of_nonneg_left (power_mono hp ha) hx)
  unfold Green.upper
  rw [add_mul,mul_assoc,mul_assoc C,add_mul X,one_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (add_le_add hu hv) hC)
  rcases hd with he | ⟨hb,hm⟩
  · simp [he]
  rw [← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((lap_barrier_bound hδ hr hm hy hp).trans
    (mul_le_mul_of_nonneg_left (power_mono hp hb) hl)) (abs_nonneg _)

end Shear

end

end JabinWang
