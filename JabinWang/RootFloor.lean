import JabinWang.RootChain

/-!
# A dimension and moment dependent density floor

The first scale with oscillation at most one quarter determines a
finite number of segments between any two points in the unit ball.
The resulting lower bound uses only the dimension and the weighted
score growth constant.
-/

namespace JabinWang.Inviscid
open MeasureTheory Real Morrey FirstOrder Filter Topology

variable {d : ℕ} {p : Cell d → ℝ} {M c : ℝ}

theorem exists_quarter_scale (d : ℕ) (M : ℝ) :
    ∃ k : ℕ, oscillationFactor d * (11 ^ d * M) / 2 ^ k ≤ 1/4 := by
  have h : Tendsto (fun k : ℕ => oscillationFactor d * (11 ^ d * M) / 2 ^ k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  exact (h.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1/4))).exists

noncomputable def quarterScale (d : ℕ) (M : ℝ) := Nat.find (exists_quarter_scale d M)

noncomputable def chainLength (d k : ℕ) : ℕ := 2 * 2 ^ ((d+1)*k)

theorem chainLength_radius (d k : ℕ) : (chainLength d k : ℝ) * radius d k = 2 := by
  rw [chainLength, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, radius]
  field_simp

noncomputable def densityFloor (d : ℕ) (M : ℝ) : ℝ :=
  (1/2) ^ ((d+1) * 2 ^ chainLength d (quarterScale d M))

theorem densityFloor_pos (d : ℕ) (M : ℝ) : 0 < densityFloor d M := by
  unfold densityFloor
  positivity

theorem CellLipschitz.floor_of_anchor (h : CellLipschitz p) (hc : 0 < c) (hl : ∀ x, c ≤ p x)
    (hM : 0 ≤ M) (hs : ScoreGrowth (law p) (spatialScore p) M)
    {x : Cell d} (hx : ‖x‖ ≤ 1) (hp : 1/2 ≤ p x) (y : Cell d) :
    densityFloor d M ≤ p y := by
  let k := quarterScale d M
  have hk : oscillationFactor d * (11 ^ d * M) / 2 ^ k ≤ 1/4 :=
    Nat.find_spec (exists_quarter_scale d M)
  have hy : ‖fracCell y‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    rw [fracCell, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  have hxy : dist x (fracCell y) ≤ (chainLength d k : ℝ) * radius d k := by
    rw [chainLength_radius, dist_eq_norm_sub]
    exact (norm_sub_le _ _).trans ((add_le_add hx hy).trans_eq (by norm_num))
  have he := root_chain h hc hl hM hs hk hx hp _ hy hxy
  rw [periodic_fracCell h.1 y] at he
  exact (pow_le_pow_left₀ (by norm_num) he ((d+1)*2^chainLength d k)).trans_eq
    (orderRoot_pow (by positivity) (hc.trans_le (hl y)))

end JabinWang.Inviscid
