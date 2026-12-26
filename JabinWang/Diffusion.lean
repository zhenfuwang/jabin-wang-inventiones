import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The diffusion contribution to relative entropy

In Lemma 2 the measure `μ` represents `ρ_N(s,X) dX ds`. The fields `u` and `v`
are the particle and reference logarithmic gradients, indexed by particle.
Then `scoreEnergy μ (u - v)` is the integrated relative Fisher information.

The analytic input `hibp` identifies the integral `L` of the sum of the ratios
`Δᵢ ρ̄_N / ρ̄_N` with the difference of the reference energy and the cross term.
For a PDE application one must justify the weak score identities and integrate
by parts against `ρ_N / ρ̄_N` with no boundary term. The estimates here start from
that identity and square integrability of the scores.
-/

namespace JabinWang

open Finset MeasureTheory
open scoped RealInnerProductSpace

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] {N : ℕ}

/-- Integrated squared score, summed over all particles. -/
noncomputable def scoreEnergy (μ : Measure Ω) (u : Fin N → Ω → E) : ℝ :=
  ∑ i, ∫ x, ‖u i x‖ ^ 2 ∂μ

theorem scoreEnergy_nonneg (μ : Measure Ω) (u : Fin N → Ω → E) : 0 ≤ scoreEnergy μ u :=
  sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

variable [InnerProductSpace ℝ E]

/-- Integrated cross term between the two scores. -/
noncomputable def scoreCross (μ : Measure Ω) (u v : Fin N → Ω → E) : ℝ :=
  ∑ i, ∫ x, ⟪u i x, v i x⟫ ∂μ

/-- Pointwise completion of the square in (30) after integration by parts. -/
theorem score_completion_pointwise (a b : E) :
    -‖b‖ ^ 2 + 2 * ⟪a, b⟫ - ‖a‖ ^ 2 = -‖a - b‖ ^ 2 := by
  rw [norm_sub_sq_real]
  ring

variable {μ : Measure Ω} {u v : Fin N → Ω → E} {L σ σN β : ℝ}

private theorem integrable_score_inner {a b : Ω → E} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    Integrable (fun x => ⟪a x, b x⟫) μ := by
  have ha2 := ha.integrable_norm_pow (p := 2) (by decide)
  have hb2 := hb.integrable_norm_pow (p := 2) (by decide)
  have hd2 := (ha.sub hb).integrable_norm_pow (p := 2) (by decide)
  refine (((ha2.add hb2).sub hd2).div_const 2).congr ?_
  filter_upwards with x
  simp only [Pi.add_apply, Pi.sub_apply, norm_sub_sq_real]
  ring

theorem scoreEnergy_sub (hu : ∀ i, MemLp (u i) 2 μ) (hv : ∀ i, MemLp (v i) 2 μ) :
    scoreEnergy μ (u - v) = scoreEnergy μ u - 2 * scoreCross μ u v + scoreEnergy μ v := by
  unfold scoreEnergy scoreCross
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hu2 := (hu i).integrable_norm_pow (p := 2) (by decide)
  have hv2 := (hv i).integrable_norm_pow (p := 2) (by decide)
  have hcross := (integrable_score_inner (hu i) (hv i)).const_mul 2
  have hsub : Integrable (fun x => ‖u i x‖ ^ 2 - 2 * ⟪u i x, v i x⟫) μ := hu2.sub hcross
  simp only [Pi.sub_apply, norm_sub_sq_real]
  rw [integral_add hsub hv2, integral_sub hu2 hcross, integral_const_mul]

/-- Equation (30) with the integrated Laplacian ratio expressed by parts. -/
theorem score_completion (hu : ∀ i, MemLp (u i) 2 μ) (hv : ∀ i, MemLp (v i) 2 μ)
    (hibp : L = scoreEnergy μ v - scoreCross μ u v) :
    -L + scoreCross μ u v - scoreEnergy μ u = -scoreEnergy μ (u - v) := by
  rw [hibp, scoreEnergy_sub hu hv]
  ring

/-- Apply the square identity with both signs of the reference field. -/
theorem abs_scoreCross_le (hu : ∀ i, MemLp (u i) 2 μ) (hv : ∀ i, MemLp (v i) 2 μ) :
    |scoreCross μ u v| ≤ (scoreEnergy μ u + scoreEnergy μ v) / 2 := by
  have hminus := scoreEnergy_nonneg μ (u - v)
  have hplus := scoreEnergy_nonneg μ (u - -v)
  rw [scoreEnergy_sub hu hv] at hminus
  rw [scoreEnergy_sub hu (show ∀ i, MemLp ((-v) i) 2 μ from fun i => (hv i).neg)] at hplus
  have hneg : scoreCross μ u (-v) = -scoreCross μ u v := by
    simp [scoreCross, inner_neg_right, integral_neg]
  have he : scoreEnergy μ (-v) = scoreEnergy μ v := by simp [scoreEnergy]
  rw [hneg, he] at hplus
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The viscosity error in (31), before inserting the Fisher and reference score bounds. -/
theorem viscosity_mismatch_le (hu : ∀ i, MemLp (u i) 2 μ) (hv : ∀ i, MemLp (v i) 2 μ)
    (hibp : L = scoreEnergy μ v - scoreCross μ u v) :
    |(σ - σN) * L| ≤ |σ - σN| * (scoreEnergy μ u + 2 * scoreEnergy μ v) := by
  rw [abs_mul, hibp]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
  rw [abs_of_nonneg (scoreEnergy_nonneg μ v)]
  linarith [abs_scoreCross_le hu hv, scoreEnergy_nonneg μ u, scoreEnergy_nonneg μ v]

/-- Combine (30) and (31) in the diffusion term of (29). The lower bound `β`
for particle diffusivity is independent of the limiting diffusivity `σ`. -/
theorem diffusion_le (hu : ∀ i, MemLp (u i) 2 μ) (hv : ∀ i, MemLp (v i) 2 μ)
    (hibp : L = scoreEnergy μ v - scoreCross μ u v) (hσ : β ≤ σN) :
    -σ * L + σN * scoreCross μ u v - σN * scoreEnergy μ u ≤
      -β * scoreEnergy μ (u - v) + |σ - σN| * (scoreEnergy μ u + 2 * scoreEnergy μ v) := by
  calc
    _ = -σN * scoreEnergy μ (u - v) + (σN - σ) * L := by
      rw [hibp, scoreEnergy_sub hu hv]
      ring
    _ ≤ _ := by
      refine add_le_add (mul_le_mul_of_nonneg_right (neg_le_neg hσ)
        (scoreEnergy_nonneg μ (u - v))) ((le_abs_self _).trans ?_)
      rw [abs_sub_comm σ σN]
      exact viscosity_mismatch_le hu hv hibp

omit [InnerProductSpace ℝ E] in
/-- The normalized coefficient in (31). Here `E₀` bounds the unnormalized
entropy drop in (9), `K` and `D` bound the two divergence norms, and `M`
bounds the reference score. The formula also makes sense at time zero. -/
theorem score_budget_of_energy_bounds {t E₀ K D M : ℝ}
    (hN : 0 < N) (hβ : 0 < β) (hσ : β ≤ σN)
    (hparticle : σN / 2 * scoreEnergy μ u ≤ E₀ + N * t * (K ^ 2 / (2 * β) + D))
    (hreference : scoreEnergy μ v ≤ N * t * M ^ 2) :
    (scoreEnergy μ u + 2 * scoreEnergy μ v) / N ≤
      2 * E₀ / (N * β) + t * (2 * M ^ 2 + K ^ 2 / β ^ 2 + 2 * D / β) := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpart : scoreEnergy μ u ≤ (E₀ + N * t * (K ^ 2 / (2 * β) + D)) / (β / 2) := by
    rw [le_div_iff₀ (half_pos hβ), mul_comm]
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hσ (by norm_num))
      (scoreEnergy_nonneg μ u)).trans hparticle
  refine (div_le_div_of_nonneg_right (add_le_add hpart
    (mul_le_mul_of_nonneg_left hreference (by norm_num : (0 : ℝ) ≤ 2))) hNr.le).trans_eq ?_
  field_simp
  ring

/-- Lemma 2 at a fixed time, conditional on (29), the weak integration by
parts identity and the score bounds. The signed interaction terms in (29)
are combined in `I`, and `F` is the integrated relative Fisher information per particle. -/
theorem entropy_balance_of_scores (hu : ∀ i, MemLp (u i) 2 μ) (hv : ∀ i, MemLp (v i) 2 μ)
    (hibp : L = scoreEnergy μ v - scoreCross μ u v) (hσ : β ≤ σN)
    {Ht H0 I R F : ℝ} (hN : 0 < N)
    (hweak : Ht ≤ H0 + I + (-σ * L + σN * scoreCross μ u v - σN * scoreEnergy μ u) / N)
    (hbudget : (scoreEnergy μ u + 2 * scoreEnergy μ v) / N ≤ R)
    (hF : scoreEnergy μ (u - v) / N = F) :
    Ht ≤ H0 + |σ - σN| * R + (I - β * F) := by
  have hd := div_le_div_of_nonneg_right (diffusion_le (σ := σ) hu hv hibp hσ)
    (Nat.cast_pos.mpr hN : (0 : ℝ) < N).le
  rw [add_div, mul_div_assoc, hF, mul_div_assoc] at hd
  have herr := mul_le_mul_of_nonneg_left hbudget (abs_nonneg (σ - σN))
  linarith only [hweak, hd, herr]

end JabinWang
