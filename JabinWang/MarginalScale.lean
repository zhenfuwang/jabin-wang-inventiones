import JabinWang.WeightedChaos

/-!
# Growing marginals with an arbitrary initial entropy error
-/

namespace JabinWang

open Filter Real
open scoped ENNReal Topology

variable {m : ℕ → ℕ} {j : ℕ} {H : ℕ → ℝ≥0∞} {σ : ℝ} {ν : ℕ → ℝ}

/-- Weight each source of error by the indicated power of the
marginal order. Using extended initial entropy rules out infinite
initial data for all sufficiently large particle counts. -/
structure MarginalScale (m : ℕ → ℕ) (j : ℕ) (H : ℕ → ℝ≥0∞) (σ : ℝ) (ν : ℕ → ℝ) : Prop where
  positive : ∀ᶠ N in atTop, 0 < m N
  order : Tendsto (fun N => (m N : ℝ)^j / N) atTop (𝓝 0)
  initial : Tendsto (fun N => (m N : ℝ≥0∞)^j * H N) atTop (𝓝 0)
  diffusion : Tendsto (fun N => (m N : ℝ)^j * (σ - ν N)^2) atTop (𝓝 0)

namespace MarginalScale

variable (h : MarginalScale m j H σ ν)
include h

theorem finite : ∀ᶠ N in atTop, H N ≠ ∞ := by
  filter_upwards [h.positive, h.initial.eventually (gt_mem_nhds ENNReal.zero_lt_top)]
    with N hn hi
  intro he
  change (m N : ℝ≥0∞)^j * H N < ∞ at hi
  rw [he, ENNReal.mul_top (by positivity)] at hi
  exact lt_irrefl _ hi

theorem initial_real :
    Tendsto (fun N => (m N : ℝ)^j * (H N).toReal) atTop (𝓝 0) := by
  simpa [Function.comp_def, ENNReal.toReal_mul] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h.initial

theorem viscosity : Tendsto ν atTop (𝓝 σ) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hu := h.diffusion.sqrt
  rw [Real.sqrt_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [h.positive] with N hn
  rw [dist_comm, Real.dist_eq, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_mul_of_one_le_left (sq_nonneg _)
    (one_le_pow₀ (by exact_mod_cast hn : (1 : ℝ) ≤ m N)))

theorem upper (hσ : 0 < σ) (A L T : ℝ) :
    Tendsto (fun N => (m N : ℝ≥0∞)^j * ENNReal.ofReal
      (shiftedUpper N (H N).toReal A (viscosityRate σ (ν N) L) T)) atTop (𝓝 0) := by
  simpa only [Nat.cast_pow] using tendsto_weighted_quadratic
    (m := fun N => m N ^ j) (H := fun N => (H N).toReal) hσ h.viscosity
      (by simpa only [Nat.cast_pow] using h.order)
      (by simpa only [Nat.cast_pow] using h.initial_real)
      (by simpa only [Nat.cast_pow] using h.diffusion) A L T

end MarginalScale

theorem MarginalScale.gradient (h : MarginalScale m j H σ ν)
    (hσ : 0 < σ) (A L T D : ℝ) {Y : ℕ → ℝ≥0∞}
    (hb : ∀ᶠ N in atTop,
      let U := shiftedUpper N (H N).toReal A (viscosityRate σ (ν N) L) T
      0 ≤ U ∧ Y N ≤ ENNReal.ofReal (D * √((m N : ℝ)^j * U))) :
    Tendsto Y atTop (𝓝 0) := by
  have hu := ENNReal.tendsto_ofReal (((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (h.upper hσ A L T)).sqrt.const_mul D)
  rw [ENNReal.toReal_zero, Real.sqrt_zero, mul_zero, ENNReal.ofReal_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => zero_le _) ?_
  filter_upwards [hb] with N hn
  simpa only [Function.comp_apply, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal hn.1] using hn.2

theorem MarginalScale.congr {H' : ℕ → ℝ≥0∞} (h : MarginalScale m j H σ ν)
    (he : H =ᶠ[atTop] H') : MarginalScale m j H' σ ν := by
  refine ⟨h.positive, h.order, h.initial.congr' ?_, h.diffusion⟩
  filter_upwards [he] with N hN using congrArg ((m N : ℝ≥0∞)^j * ·) hN

/-- A higher power of a positive marginal order gives the lower power
conditions for free. -/
theorem MarginalScale.mono {i : ℕ} (h : MarginalScale m j H σ ν) (hij : i ≤ j) :
    MarginalScale m i H σ ν := by
  have hle : ∀ᶠ N in atTop, (m N : ℝ)^i ≤ (m N : ℝ)^j := by
    filter_upwards [h.positive] with N hn
    exact pow_le_pow_right₀ (by exact_mod_cast hn : (1:ℝ) ≤ m N) hij
  refine ⟨h.positive, ?_, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h.order
      (Eventually.of_forall fun _ => by positivity) ?_
    exact hle.mono fun N hi => div_le_div_of_nonneg_right hi (Nat.cast_nonneg N)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h.initial
      (Eventually.of_forall fun _ => zero_le _) ?_
    filter_upwards [h.positive] with N hn
    have hn' : (1 : ℝ≥0∞) ≤ m N := by exact_mod_cast hn
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn' hij) (zero_le _)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h.diffusion
      (Eventually.of_forall fun _ => by positivity) ?_
    exact hle.mono fun _ hi => mul_le_mul_of_nonneg_right hi (sq_nonneg _)

end JabinWang
