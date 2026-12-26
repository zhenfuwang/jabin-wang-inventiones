import JabinWang.FisherTime
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner

/-!
# Weak divergence pairings against the particle density

A bounded potential acts continuously on integrable gradients. This lets
us transfer integration by parts from test functions to a density whose
gradient is its score times the density. The divergence can be a
distribution, so the convergence hypothesis concerns its scalar action.
-/

namespace JabinWang

open MeasureTheory Filter Finset Set
open scoped Topology RealInnerProductSpace ENNReal

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {N : ℕ} {m : Measure Ω} {B : ℝ}

private theorem integrable_inner_bounded {g w : Ω → E} (hg : Integrable g m)
    (hwm : AEStronglyMeasurable w m) (hw : ∀ᵐ x ∂m, ‖w x‖ ≤ B) :
    Integrable (fun x => ⟪g x, w x⟫) m := by
  refine (hg.norm.mul_const B).mono' (hg.aestronglyMeasurable.inner hwm) ?_
  filter_upwards [hw] with x hx
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))

/-- Continuity of one gradient pairing for a fixed essentially bounded potential. -/
theorem tendsto_inner_bounded {g : ℕ → Ω → E} {g₀ w : Ω → E}
    (hwm : AEStronglyMeasurable w m) (hw : ∀ᵐ x ∂m, ‖w x‖ ≤ B)
    (hg : ∀ n, Integrable (g n) m) (h₀ : Integrable g₀ m)
    (hconv : Tendsto (fun n => ∫ x, ‖g n x - g₀ x‖ ∂m) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ⟪g n x, w x⟫ ∂m) atTop (𝓝 (∫ x, ⟪g₀ x, w x⟫ ∂m)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim := hconv.mul_const B
  rw [zero_mul] at hlim
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
  have hi := integrable_inner_bounded (hg n) hwm hw
  have hj := integrable_inner_bounded h₀ hwm hw
  rw [← integral_sub hi hj, ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (hi.sub hj).norm (((hg n).sub h₀).norm.mul_const B) ?_)
  filter_upwards [hw] with x hx
  rw [← inner_sub_left]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))

/-- A weak divergence identity for test gradients passes to their `L¹` limit. -/
theorem bounded_divergence_limit {w g₀ : Fin N → Ω → E} {g : ℕ → Fin N → Ω → E}
    {D : ℕ → ℝ} {d : ℝ} (hwm : ∀ i, AEStronglyMeasurable (w i) m)
    (hw : ∀ i, ∀ᵐ x ∂m, ‖w i x‖ ≤ B)
    (hg : ∀ n i, Integrable (g n i) m) (h₀ : ∀ i, Integrable (g₀ i) m)
    (hconv : ∀ i, Tendsto (fun n => ∫ x, ‖g n i x - g₀ i x‖ ∂m) atTop (𝓝 0))
    (hweak : ∀ n, D n = -∑ i, ∫ x, ⟪g n i x, w i x⟫ ∂m)
    (hlim : Tendsto D atTop (𝓝 d)) :
    d = -∑ i, ∫ x, ⟪g₀ i x, w i x⟫ ∂m := by
  apply tendsto_nhds_unique hlim
  rw [funext hweak]
  exact (tendsto_finset_sum univ fun i _ =>
    tendsto_inner_bounded (hwm i) (hw i) (fun n => hg n i) (h₀ i) (hconv i)).neg

/-- Approximation data for a divergence paired with a test of weak gradient
`g₀`. Only the scalar action of the distribution on approximants is used.
The parameter `d` denotes its limiting action. -/
def WeakDivergencePairing (m : Measure Ω) (w g₀ : Fin N → Ω → E) (d : ℝ) : Prop :=
  (∀ i, AEStronglyMeasurable (w i) m) ∧
  (∃ B : ℝ, ∀ i, ∀ᵐ x ∂m, ‖w i x‖ ≤ B) ∧
  (∀ i, Integrable (g₀ i) m) ∧
  ∃ (g : ℕ → Fin N → Ω → E) (D : ℕ → ℝ), (∀ n i, Integrable (g n i) m) ∧
    (∀ i, Tendsto (fun n => ∫ x, ‖g n i x - g₀ i x‖ ∂m) atTop (𝓝 0)) ∧
    (∀ n, D n = -∑ i, ∫ x, ⟪g n i x, w i x⟫ ∂m) ∧ Tendsto D atTop (𝓝 d)

theorem WeakDivergencePairing.by_parts {w g₀ : Fin N → Ω → E} {d : ℝ}
    (h : WeakDivergencePairing m w g₀ d) :
    d = -∑ i, ∫ x, ⟪g₀ i x, w i x⟫ ∂m := by
  obtain ⟨hwm, ⟨_, hw⟩, h₀, _, _, hg, hconv, hweak, hlim⟩ := h
  exact bounded_divergence_limit hwm hw hg h₀ hconv hweak hlim

/-- Apply a distributional divergence identity on an admissible test class.
The action on the approximants can be evaluated without a pointwise
representative of the divergence. -/
theorem WeakDivergencePairing.of_tests {w g₀ : Fin N → Ω → E} {d : ℝ}
    {T : Type*} {A : T → Prop} {grad : T → Fin N → Ω → E} {action : T → ℝ} {φ : ℕ → T}
    (hwm : ∀ i, AEStronglyMeasurable (w i) m) (hw : ∀ i, ∀ᵐ x ∂m, ‖w i x‖ ≤ B)
    (hid : ∀ ψ, A ψ → action ψ = -∑ i, ∫ x, ⟪grad ψ i x, w i x⟫ ∂m)
    (hφ : ∀ n, A (φ n)) (hg : ∀ n i, Integrable (grad (φ n) i) m)
    (h₀ : ∀ i, Integrable (g₀ i) m)
    (hconv : ∀ i, Tendsto (fun n => ∫ x, ‖grad (φ n) i x - g₀ i x‖ ∂m) atTop (𝓝 0))
    (hlim : Tendsto (fun n => action (φ n)) atTop (𝓝 d)) :
    WeakDivergencePairing m w g₀ d :=
  ⟨hwm, ⟨B, hw⟩, h₀, (fun n => grad (φ n)), (fun n => action (φ n)), hg, hconv,
    (fun n => hid _ (hφ n)), hlim⟩

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {s d : ℝ}
  {ρ : ℝ → Y → ℝ} {u v w : Fin N → ℝ × Y → E}

/-- The gradient of the density is represented by the density times its
score. The divergence action is integrated over the time interval. -/
def DensityDivergencePairing (ν : Measure Y) (ρ : ℝ → Y → ℝ) (s : ℝ)
    (u w : Fin N → ℝ × Y → E) (d : ℝ) : Prop :=
  WeakDivergencePairing ((volume.restrict (Ioc 0 s)).prod ν) w
    (fun i z => ρ z.1 z.2 • u i z) d

/-- Transfer integration by parts to the particle law. In (8), take
`d = divEmp / N` and `w` the empirical average of the bounded potential. -/
theorem DensityDivergencePairing.score (h : DensityDivergencePairing ν ρ s u w d)
    (hm : Measurable (Function.uncurry ρ)) (hρ : ∀ q x, 0 ≤ ρ q x) :
    -d = scoreCross (particleLaw ν ρ s) u w := by
  have he := WeakDivergencePairing.by_parts h
  rw [he, neg_neg, scoreCross]
  refine sum_congr rfl fun i _ => ?_
  have hwm : Measurable (fun z : ℝ × Y => ENNReal.ofReal (ρ z.1 z.2)) := hm.ennreal_ofReal
  rw [particleLaw, integral_withDensity_eq_integral_toReal_smul hwm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hρ _ _), smul_eq_mul,
    real_inner_smul_left]

/-- The integrated Laplacian identity in (30). For the reference score
`v`, the divergence is the sum of Laplacian ratios `L` minus its squared
norm. The identity follows by testing this divergence against the density. -/
theorem DensityDivergencePairing.laplacian {L : ℝ × Y → ℝ}
    (h : DensityDivergencePairing ν ρ s u v
      (∫ z, L z - ∑ i, ‖v i z‖ ^ 2 ∂particleLaw ν ρ s))
    (hm : Measurable (Function.uncurry ρ)) (hρ : ∀ q x, 0 ≤ ρ q x)
    (hL : Integrable L (particleLaw ν ρ s))
    (hv : ∀ i, MemLp (v i) 2 (particleLaw ν ρ s)) :
    (∫ z, L z ∂particleLaw ν ρ s) =
      scoreEnergy (particleLaw ν ρ s) v - scoreCross (particleLaw ν ρ s) u v := by
  have hi (i : Fin N) (_ : i ∈ Finset.univ) :
      Integrable (fun z => ‖v i z‖ ^ 2) (particleLaw ν ρ s) :=
    (hv i).integrable_norm_pow (p := 2) (by decide)
  have he := h.score hm hρ
  rw [integral_sub hL (integrable_finset_sum univ hi), integral_finset_sum univ hi] at he
  rw [scoreEnergy, ← he]
  ring

end JabinWang
