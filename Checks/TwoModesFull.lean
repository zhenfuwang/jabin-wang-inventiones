import Checks.TwoModesAll

/-!
# Exact thresholds for gradients on the entire configuration space
-/

namespace JabinWang
namespace Checks.TwoModes
open MeasureTheory Real Set Filter
open Lacunary hiding reference
open scoped ENNReal Topology RealInnerProductSpace

variable {T s t a b : ℝ} {N k n : ℕ} {ψ : Cell 2 → ℝ}
  {ρ η : ℝ → (Fin k → Cell 2) → ℝ}
  {v u : Fin k → ℝ × (Fin k → Cell 2) → EuclideanSpace ℝ (Fin 2)}
  {w : Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)}


/-- The squared perturbation is exactly the reciprocal of N to power p. -/
noncomputable def power (p N : ℕ) : ℝ := 1 / √((N:ℝ)^p)

theorem power_mem (p : ℕ) (hN : 0 < N) : power p N ∈ Icc 0 1 := by
  have h : (1:ℝ) ≤ N := by exact_mod_cast hN
  exact ⟨by unfold power; positivity, div_le_one_of_le₀
    (one_le_sqrt.mpr (one_le_pow₀ h)) (sqrt_nonneg _)⟩

theorem power_sq (p N : ℕ) : power p N ^ 2 = 1 / (N:ℝ)^p := by
  rw [power, div_pow, one_pow, sq_sqrt (by positivity)]

theorem power_iff (p j : ℕ) :
    Tendsto (fun N : ℕ => (N:ℝ)^j * power p N ^ 2) atTop (𝓝 0) ↔ j < p := by
  simp only [power_sq, mul_one_div]
  constructor
  · intro h
    by_contra! hn
    obtain ⟨N,hN,hlt⟩ := ((eventually_gt_atTop (0:ℕ)).and
      (h.eventually (gt_mem_nhds zero_lt_one))).exists
    have hp : (1:ℝ) ≤ N := by exact_mod_cast hN
    exact (not_le_of_gt hlt) ((one_le_div (by positivity : 0 < (N:ℝ)^p)).mpr
      (pow_le_pow_right₀ hp hn))
  · intro hj
    have ht := tendsto_one_div_atTop_nhds_zero_nat.pow (p-j)
    rw [zero_pow (by omega : p-j ≠ 0)] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hn : (N:ℝ) ≠ 0 := by positivity
    rw [div_pow, one_pow, pow_sub₀ _ hn hj.le, ← div_eq_mul_inv, one_div_div]

/-- Even with all labels observed, different norms can give different
answers. The gradients are chosen before the three tests. -/
theorem full_order (hT : 0 < T) (p : ℕ) :
    ∃ W : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2),
      (∀ N, 0 < N → CompactEntropySolution (particles (power p N) T N) (W N) shearBasis
        (shearField singularProfile) 0 lineKernel 1 T) ∧
      (Tendsto (fun N => marginalDerivativeError N (W N) shearBasis reference T)
        atTop (𝓝 0) ↔ 1 < p) ∧
      (Tendsto (fun N => euclideanSobolevError N (particles (power p N) T N) (W N)
        shearBasis reference T) atTop (𝓝 0) ↔ 2 < p) ∧
      (Tendsto (fun N => marginalSobolevError N (particles (power p N) T N) (W N)
        shearBasis reference T) atTop (𝓝 0) ↔ 3 < p) := by
  have hs (N : ℕ) (hn : 0 < N) :
      ∃ w, CompactEntropySolution (particles (power p N) T N) w shearBasis
        (shearField singularProfile) 0 lineKernel 1 T :=
    solution hT (power_mem p hn).1 (power_mem p hn).2 N
  choose! W hw using hs
  have hm : ∀ᶠ N : ℕ in atTop, 0 < N ∧ N ≤ N :=
    (eventually_gt_atTop 0).mono fun _ hn => ⟨hn, le_rfl⟩
  obtain ⟨h₁,h₂,h₃⟩ := gradient_iff_all (A := power p) (m := fun N => N) hT
    (fun _ hn => power_mem p hn) hw hm
  exact ⟨W, hw, h₁.trans (power_iff p 1), h₂.trans (power_iff p 2), h₃.trans (power_iff p 3)⟩

end Checks.TwoModes

end JabinWang
