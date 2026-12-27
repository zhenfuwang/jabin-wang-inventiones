import JabinWang.WeightedChaos

/-!
# Observation scales for noninteracting particles
-/

namespace JabinWang

open Filter Real
open scoped ENNReal Topology

variable {m : ℕ → ℕ} {j : ℕ} {H : ℕ → ℝ≥0∞} {σ : ℝ} {ν : ℕ → ℝ}


/-- In the absence of interactions only initial entropy and the
diffusivity mismatch constrain the number of observed labels. -/
structure NoninteractingScale (m : ℕ → ℕ) (j : ℕ) (H : ℕ → ℝ≥0∞) (σ : ℝ)
    (ν : ℕ → ℝ) : Prop where
  positive : ∀ᶠ N in atTop, 0 < m N
  initial : Tendsto (fun N => (m N : ℝ≥0∞)^j * H N) atTop (𝓝 0)
  diffusion : Tendsto (fun N => (m N : ℝ)^j * (σ - ν N)^2) atTop (𝓝 0)

namespace NoninteractingScale

variable (h : NoninteractingScale m j H σ ν)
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

theorem upper (hσ : 0 < σ) (L T : ℝ) :
    Tendsto (fun N => (m N : ℝ)^j *
      ((H N).toReal + viscosityRate σ (ν N) L * T)) atTop (𝓝 0) := by
  have hν := h.viscosity.const_mul 2
  have hb := ((h.diffusion.div hν (by positivity)).mul_const (L^2)).mul_const T
  have hu := h.initial_real.add hb
  rw [zero_div, zero_mul, zero_mul, add_zero] at hu
  exact hu.congr' (Eventually.of_forall fun _ => by simp only [Pi.div_apply, viscosityRate]; ring)

theorem gradient (hσ : 0 < σ) (L T D : ℝ) {Y : ℕ → ℝ≥0∞}
    (hb : ∀ᶠ N in atTop, Y N ≤ ENNReal.ofReal
      (D * √((m N : ℝ)^j * ((H N).toReal + viscosityRate σ (ν N) L * T)))) :
    Tendsto Y atTop (𝓝 0) := by
  have ht := ENNReal.tendsto_ofReal ((h.upper hσ L T).sqrt.const_mul D)
  rw [sqrt_zero, mul_zero, ENNReal.ofReal_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => zero_le _) hb

end NoninteractingScale

end JabinWang
