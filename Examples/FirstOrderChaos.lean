import Checks.LacunaryLimit

/-!
# A singular line kernel, an unbounded shear and a first-order heat flow
-/

namespace JabinWang

open MeasureTheory Real Set Filter Checks
open scoped ENNReal Topology

namespace Examples.FirstOrderChaos

/-- The sign alternates and the magnitude is proportional to the inverse
square root of the particle count. -/
noncomputable def viscosity (N : ℕ) := 1 + (-1:ℝ)^N / (2 * √N)

noncomputable def law (T : ℝ) (N : ℕ) := Lacunary.particles T (viscosity N) N

theorem gap (N : ℕ) : |1 - viscosity N| = 1 / (2 * √N) := by
  rw [viscosity, sub_add_cancel_left, abs_neg, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_nonneg (by positivity : 0 ≤ 2 * √N)]

theorem lower (N : ℕ) (hn : 0 < N) : 1/2 ≤ viscosity N := by
  have hs : (1:ℝ) ≤ √N := one_le_sqrt.mpr (by exact_mod_cast hn)
  have hl := (le_abs_self _).trans_eq (gap N)
  have hb : 1 / (2 * √N) ≤ (1:ℝ) / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

theorem square (N : ℕ) : (1 - viscosity N)^2 = (1/4:ℝ) / N := by
  rw [← sq_abs, gap, div_pow, one_pow, mul_pow, sq_sqrt (Nat.cast_nonneg _)]
  ring

/-- The linear condition on the mismatch cannot supply a uniform
inverse-count estimate for this sequence. -/
theorem beyond_linear (S : ℝ) : ∀ᶠ N in atTop, S / N < |1 - viscosity N| := by
  filter_upwards [eventually_gt_atTop 0, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop ((2*S)^2))] with N hn hs
  have hh := Real.sqrt_lt_sqrt (by positivity) hs
  rw [Real.sqrt_sq_eq_abs] at hh
  have hx := (le_abs_self _).trans_lt hh
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  rw [gap, div_lt_div_iff₀ hp (by positivity), one_mul]
  nlinarith only [mul_lt_mul_of_pos_right hx (Real.sqrt_pos.mpr hp), Real.sq_sqrt hp.le]

theorem assumptions {T : ℝ} (hT : 0 < T) :
    let r := Lacunary.density 1
    let F := shearField singularProfile
    Inviscid.W1Reference r T (1/2) (3/2) π ∧
    (¬ TorusReference r T (1/2)) ∧
    SpaceTimeFluxEquation lineKernel F r shearBasis 1 T ∧
    ∀ N, 0 < N → EntropySolution (law T N) shearBasis F 0 lineKernel (viscosity N) T ∧
      ExchangeableOn (law T N) T ∧
      particleKL (torusVolume 2) (law T N 0) (r 0) ≤ ENNReal.ofReal (8/49 / N) := by
  exact ⟨Lacunary.reference zero_le_one T,
    Lacunary.not_torus zero_le_one hT le_rfl (Set.mem_Ici.mpr (le_refl (1:ℝ))),
    Lacunary.equation zero_le_one hT.le, fun N hn =>
      Lacunary.data hn hT (lt_of_lt_of_le (by norm_num) (lower N hn)) 1⟩

/-- All the estimates hold for the given time sections of the laws.
The entropy constant is independent of the number of particles. -/
theorem quantitative {T : ℝ} (hT : 0 < T) :
    let L := Lacunary.rateConstant T 1 (1/2) (1/4)
    ∀ N, 0 < N →
      intervalKL (law T N) (Lacunary.density 1) T ≤ ENNReal.ofReal (L / N) ∧
      ∀ k, 0 < k → intervalMarginalError k (law T N) (Lacunary.density 1) T ≤
        ENNReal.ofReal (√(2 * k * L) / √N) := by
  intro L N hn
  have h := Lacunary.rate hT zero_lt_one (by norm_num : (0:ℝ) < 1/2)
    (lower N hn) (by norm_num : (0:ℝ) ≤ 1/4) hn (square N).le
  exact ⟨h.1,h.2.1⟩

/-- Any sublinear order of marginal is allowed. The integrated Fisher
information also vanishes for every family of weak derivative witnesses. -/
theorem convergence {T : ℝ} (hT : 0 < T) :
    Tendsto (fun N => intervalKL (law T N) (Lacunary.density 1) T) atTop (𝓝 0) ∧
    (∀ m : ℕ → ℕ, (∀ᶠ N in atTop, 0 < m N) →
      Tendsto (fun N => (m N : ℝ) / N) atTop (𝓝 0) →
      Tendsto (fun N => intervalMarginalError (m N) (law T N) (Lacunary.density 1) T)
        atTop (𝓝 0)) ∧
    (∀ w : ∀ N, Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2),
      (∀ N, 0 < N → CompactEntropySolution (law T N) (w N) shearBasis
        (shearField singularProfile) 0 lineKernel (viscosity N) T) →
      Tendsto (fun N => fisherIntegral (law T N) (w N) shearBasis (Lacunary.density 1) T)
        atTop (𝓝 0)) :=
  Lacunary.limit hT zero_lt_one (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (0:ℝ) ≤ 1/4) lower (fun N _ => (square N).le)

end Examples.FirstOrderChaos

end JabinWang
