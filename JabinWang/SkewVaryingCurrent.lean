import JabinWang.SkewApproximation

/-!
# Weak convergence of the particle current for moving skew coefficients
-/

namespace JabinWang

open MeasureTheory Filter Existence Finset
open Set (Icc Ioo Ioc Ico)
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Skew

variable {N d : ℕ} {T s τ σ : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Potential d} {L : System d E} {P : Initial N d} {v : Population N d T}
    {φ ψ : SpaceTime N d → ℝ}

variable {U : Ultrafilter ℕ} {q : ℕ → Population N d T} {B : ℕ → Potential d}

namespace Potential

theorem current_difference (M A : Potential d) (L : System d E) (v : Population N d T)
    (hφ : MovingConfiguration φ) :
    current M (L.vector v) L.e φ T - current A (L.vector v) L.e φ T =
    ∑ i, ∑ j, ∑ k, ∫ z, v.w (i,j) z *
      ((M.coeff j k (z.2 i) - A.coeff j k (z.2 i)) * dx i k φ z) ∂region N d T := by
  simp only [current, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have hi (k : Fin d) (_ : k ∈ univ) : Integrable (fun z => v.w (i,j) z *
      ((M.coeff j k (z.2 i) - A.coeff j k (z.2 i)) * dx i k φ z)) (region N d T) :=
    (v.current (i,j)).mul_of_top_left ((moving_top T (dx_moving hφ i k)).mul'
      ((coeff_top M T i j k).sub (coeff_top A T i j k)))
  rw [← integral_sub (M.entry_integrable L v hφ i j) (A.entry_integrable L v hφ i j),
    ← integral_finset_sum univ hi]
  simp only [entry, L.coordinate, rotated, mul_sum, sub_mul,
    mul_sub, sum_sub_distrib]

/-- The field part and the gradient part can converge at different rates.
Strong L¹ convergence of the matrices is enough to eliminate their
difference before taking the weak limit of the gradients. -/
theorem Approximation.current_limit (h : A.Approximation B) (L : System d E)
    (hU : (U : Filter ℕ) ≤ atTop) (hl : PopulationLimit U q v)
    (ha : GradientPairing U q) (φ : SpaceTime N d → ℝ) (hφ : MovingConfiguration φ) :
    Tendsto (fun n => current (B n) (L.vector (q n)) L.e φ T) U
      (𝓝 (current A (L.vector v) L.e φ T)) := by
  have hd : Tendsto (fun n => current (B n) (L.vector (q n)) L.e φ T -
      current A (L.vector (q n)) L.e φ T) U (𝓝 0) := by
    have he := tendsto_finset_sum univ fun i _ => tendsto_finset_sum univ fun j _ =>
      tendsto_finset_sum univ fun k _ => h.error hU ha hφ i j k
    simpa only [current_difference _ _ _ _ hφ, sum_const_zero] using he
  simpa only [sub_add_cancel,zero_add] using hd.add (A.current_limit L hl φ hφ)

end Potential

end Skew

end

end JabinWang
