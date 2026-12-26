import JabinWang.EntropyDual
import JabinWang.Theorem1AE
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuity of the dual entropy tests

Bounded approximation of a test passes through both terms of the dual
functional. For the reference product law the exponential term also
varies continuously in time under a bounded continuous log density.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped Topology ENNReal

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

private theorem tendsto_bounded_pairing {p φ : X → ℝ} {ψ : ℕ → X → ℝ} {C : ℝ}
    (hi : Integrable p ν) (hm : ∀ n, Measurable (ψ n)) (hb : ∀ n x, |ψ n x| ≤ C)
    (hlim : ∀ᵐ x ∂ν, Tendsto (fun n => ψ n x) atTop (𝓝 (φ x))) :
    Tendsto (fun n => ∫ x, p x * ψ n x ∂ν) atTop (𝓝 (∫ x, p x * φ x ∂ν)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖p x‖ * C)
    (fun n => hi.aestronglyMeasurable.mul (hm n).aestronglyMeasurable)
    (hi.norm.mul_const C) ?_ (hlim.mono fun x hx => hx.const_mul (p x))
  intro n
  filter_upwards with x
  rw [norm_mul, Real.norm_eq_abs (ψ n x)]
  exact mul_le_mul_of_nonneg_left (hb n x) (norm_nonneg _)

/-- A uniformly bounded sequence converging almost everywhere suffices
to approximate the dual test, including its exponential term. -/
theorem tendsto_entropyTest {p q φ : X → ℝ} {ψ : ℕ → X → ℝ} {C : ℝ}
    (hmp : ∫ x, p x ∂ν = 1) (hmq : ∫ x, q x ∂ν = 1)
    (hm : ∀ n, Measurable (ψ n)) (hb : ∀ n x, |ψ n x| ≤ C)
    (hlim : ∀ᵐ x ∂ν, Tendsto (fun n => ψ n x) atTop (𝓝 (φ x))) :
    Tendsto (fun n => entropyTest ν p q (ψ n)) atTop (𝓝 (entropyTest ν p q φ)) := by
  have h₁ := tendsto_bounded_pairing (integrable_of_integral_eq_one hmp) hm hb hlim
  have h₂ (n : ℕ) (x : X) : |Real.exp (ψ n x)| ≤ Real.exp C := by
    rw [Real.abs_exp, Real.exp_le_exp]
    exact (le_abs_self _).trans (hb n x)
  exact (h₁.add_const 1).sub (tendsto_bounded_pairing (integrable_of_integral_eq_one hmq)
    (fun n => (hm n).exp) h₂ (hlim.mono fun _ hx => hx.rexp))

omit [MeasurableSpace X] in
private theorem norm_log_product_le {N : ℕ} {a : X → ℝ} {B : ℝ}
    (ha : ∀ y, 0 < a y) (hb : ∀ y, ‖Real.log (a y)‖ ≤ B) (x : Fin N → X) :
    ‖Real.log (productDensity N a x)‖ ≤ N * B := by
  rw [log_productDensity (fun i => ha (x i))]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hb (x i)).trans_eq (by simp))

/-- A bounded log reference density preserves finite entropy when the
reference measure is changed to its product law. -/
theorem integrable_product_log_ratio [IsProbabilityMeasure ν] {N : ℕ} {B : ℝ}
    {p : (Fin N → X) → ℝ} {a : X → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hmp : ∫ x, p x ∂Measure.pi (fun _ => ν) = 1)
    (hi : Integrable (fun x => p x * Real.log (p x)) (Measure.pi fun _ => ν))
    (ha : ∀ y, 0 < a y) (hma : Measurable a) (hb : ∀ y, ‖Real.log (a y)‖ ≤ B) :
    Integrable (fun x => p x * Real.log (p x / productDensity N a x)) (Measure.pi fun _ => ν) := by
  have hpos (x : Fin N → X) : 0 < productDensity N a x := Finset.prod_pos fun i _ => ha (x i)
  have hl : MemLp (fun x => Real.log (productDensity N a x)) ∞ (Measure.pi fun _ => ν) :=
    memLp_top_of_bound (measurable_productDensity N hma).log.aestronglyMeasurable
      (N * B) (ae_of_all _ (norm_log_product_le ha hb))
  have he : EntropyEndpoint (Measure.pi fun _ => ν) p (productDensity N a) :=
    ⟨ae_of_all _ hp, ae_of_all _ fun x => (hpos x).le,
      ae_of_all _ fun x hx => ((hpos x).ne' hx).elim, hi,
      (integrable_of_integral_eq_one hmp).mul_of_top_left hl⟩
  exact he.integrable_log_ratio

/-- Time continuity of the reference term for each bounded measurable test.
Spatial continuity of the test is unnecessary. -/
theorem continuousOn_product_exp_test [TopologicalSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] {N : ℕ} {r : ℝ → X → ℝ} {t B : ℝ} {φ : (Fin N → X) → ℝ}
    (hr : ∀ s ∈ Icc 0 t, (∀ y, 0 < r s y) ∧ Measurable (r s))
    (hlog : Continuous (fun z : ℝ × X => Real.log (r z.1 z.2)))
    (hb : ∀ z : ℝ × X, ‖Real.log (r z.1 z.2)‖ ≤ B)
    (hφ : Measurable φ) (hC : ∃ C, ∀ x, |φ x| ≤ C) :
    ContinuousOn (fun s => ∫ x, productDensity N (r s) x * Real.exp (φ x)
      ∂Measure.pi (fun _ => ν)) (Icc 0 t) := by
  obtain ⟨C, hC⟩ := hC
  have hp (s : ℝ) (hs : s ∈ Icc 0 t) (x : Fin N → X) : 0 < productDensity N (r s) x :=
    Finset.prod_pos fun i _ => (hr s hs).1 (x i)
  refine continuousOn_of_dominated
    (fun s hs => ((measurable_productDensity N (hr s hs).2).mul hφ.exp).aestronglyMeasurable)
    ?_ (integrable_const (Real.exp (N * B + C))) ?_
  · intro s hs
    filter_upwards with x
    have hL := norm_log_product_le (hr s hs).1 (fun y => hb (s, y)) x
    rw [Real.norm_of_nonneg (mul_pos (hp s hs x) (Real.exp_pos _)).le,
      ← Real.exp_log (hp s hs x), ← Real.exp_add, Real.exp_le_exp]
    exact add_le_add ((Real.le_norm_self _).trans hL) ((le_abs_self _).trans (hC x))
  · filter_upwards with x
    have hsum : Continuous (fun s => ∑ i, Real.log (r s (x i))) :=
      continuous_finset_sum _ fun i _ => hlog.comp (continuous_id.prodMk (continuous_const (y := x i)))
    refine (hsum.rexp.mul (continuous_const (y := Real.exp (φ x)))).continuousOn.congr ?_
    intro s hs
    dsimp only
    rw [← log_productDensity (fun i => (hr s hs).1 (x i)), Real.exp_log (hp s hs x)]

end JabinWang
