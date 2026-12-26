import JabinWang.ProductDensity
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The logarithmic test and the reference equation

A one-particle derivative of the density contributes its ratio to the
density in the logarithm of the product law. The transport identity
in (28) follows by summing the reference equation, then integrating
against the particle law. The empirical drift correction is separate.
-/

namespace JabinWang
open MeasureTheory Finset Filter
open scoped RealInnerProductSpace Topology

variable {X E : Type*} {N : ℕ}

/-- Lift a one-particle quantity by summing over all coordinates. -/
noncomputable def liftSum (N : ℕ) (g : ℝ → X → ℝ) (z : ℝ × (Fin N → X)) : ℝ :=
  ∑ i, g z.1 (z.2 i)

/-- Sum the ratios of a derivative to the one-particle density. -/
noncomputable def liftRatio (N : ℕ) (r g : ℝ → X → ℝ) (z : ℝ × (Fin N → X)) : ℝ :=
  ∑ i, g z.1 (z.2 i) / r z.1 (z.2 i)

theorem log_productDensity {a : X → ℝ} {x : Fin N → X} (h : ∀ i, 0 < a (x i)) :
    Real.log (productDensity N a x) = ∑ i, Real.log (a (x i)) :=
  Real.log_prod univ _ fun i _ => (h i).ne'

private theorem hasDerivAt_log_factors {a : Fin N → ℝ → ℝ} {da : Fin N → ℝ} {t : ℝ}
    (h : ∀ i, 0 < a i t) (hd : ∀ i, HasDerivAt (a i) (da i) t) :
    HasDerivAt (fun s => Real.log (∏ i, a i s)) (∑ i, da i / a i t) t := by
  have hp : ∀ᶠ s in 𝓝 t, ∀ i, 0 < a i s :=
    eventually_all.mpr fun i => (hd i).continuousAt.eventually (lt_mem_nhds (h i))
  have hsum : HasDerivAt (fun s => ∑ i, Real.log (a i s)) (∑ i, da i / a i t) t :=
    HasDerivAt.fun_sum fun i _ => (hd i).log (h i).ne'
  exact hsum.congr_of_eventuallyEq (hp.mono fun _ hs => Real.log_prod univ _ fun i _ => (hs i).ne')

variable {r dt lap divF divMean : ℝ → X → ℝ}

/-- The time derivative of the logarithmic test, requiring positivity
and differentiability only at the time and coordinates in question. -/
theorem hasDerivAt_log_productDensity {t : ℝ} {x : Fin N → X}
    (h : ∀ i, 0 < r t (x i))
    (hd : ∀ i, HasDerivAt (fun s => r s (x i)) (dt t (x i)) t) :
    HasDerivAt (fun s => Real.log (productDensity N (r s) x)) (liftRatio N r dt (t, x)) t :=
  hasDerivAt_log_factors (a := fun i s => r s (x i)) h hd

/-- Varying particle `i` along a curve gives the logarithmic derivative
of that factor alone. All other particle coordinates remain fixed. -/
theorem hasDerivAt_log_productDensity_update {a : X → ℝ} {x : Fin N → X} {γ : ℝ → X}
    {t da : ℝ} (i : Fin N) (h : ∀ j, 0 < a (x j)) (hγ : γ t = x i)
    (hd : HasDerivAt (fun s => a (γ s)) da t) :
    HasDerivAt (fun s => Real.log (productDensity N a (Function.update x i (γ s))))
      (da / a (x i)) t := by
  let f (j : Fin N) (s : ℝ) := a (Function.update x i (γ s) j)
  let df (j : Fin N) := if j = i then da else 0
  have hpos (j : Fin N) : 0 < f j t := by simpa [f, hγ] using h j
  have hder (j : Fin N) : HasDerivAt (f j) (df j) t := by
    by_cases he : j = i
    · subst j
      simpa [f, df] using hd
    · simpa [f, df, he] using hasDerivAt_const t (a (x j))
  have hsum : (∑ j, df j / f j t) = da / a (x i) := by
    rw [sum_eq_single i]
    · simp [f, df, hγ]
    · intro j _ hj
      simp [df, hj]
    · simp
  rw [← hsum]
  exact hasDerivAt_log_factors hpos hder

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {b : ℝ → X → E} {v : Fin N → ℝ × (Fin N → X) → E} {σ : ℝ}

/-- The reference drift paired with the spatial gradient of the test. -/
noncomputable def meanTransport (b : ℝ → X → E) (v : Fin N → ℝ × (Fin N → X) → E)
    (z : ℝ × (Fin N → X)) : ℝ :=
  ∑ i, ⟪b z.1 (z.2 i), v i z⟫

/-- Reference part of (28), before the empirical drift correction. -/
theorem log_product_transport {z : ℝ × (Fin N → X)}
    (hr : ∀ i, 0 < r z.1 (z.2 i))
    (hpde : ∀ i, dt z.1 (z.2 i) + r z.1 (z.2 i) * ⟪b z.1 (z.2 i), v i z⟫ +
        r z.1 (z.2 i) * (divF z.1 (z.2 i) + divMean z.1 (z.2 i)) = σ * lap z.1 (z.2 i)) :
    liftRatio N r dt z + meanTransport b v z =
      σ * liftRatio N r lap z - liftSum N divF z - liftSum N divMean z := by
  unfold liftRatio meanTransport liftSum
  rw [← sum_add_distrib, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  field_simp [(hr i).ne']
  linarith only [hpde i]

/-- Integrated reference identity for the logarithmic test of (6). -/
theorem integral_log_product_transport [MeasurableSpace X] {μ : Measure (ℝ × (Fin N → X))}
    (hr : ∀ᵐ z ∂μ, ∀ i, 0 < r z.1 (z.2 i))
    (hpde : ∀ᵐ z ∂μ, ∀ i, dt z.1 (z.2 i) + r z.1 (z.2 i) * ⟪b z.1 (z.2 i), v i z⟫ +
        r z.1 (z.2 i) * (divF z.1 (z.2 i) + divMean z.1 (z.2 i)) = σ * lap z.1 (z.2 i))
    (ht : Integrable (liftRatio N r dt) μ) (hb : Integrable (meanTransport b v) μ)
    (hl : Integrable (liftRatio N r lap) μ) (hF : Integrable (liftSum N divF) μ)
    (hK : Integrable (liftSum N divMean) μ) :
    (∫ z, liftRatio N r dt z ∂μ) + (∫ z, meanTransport b v z ∂μ) =
      σ * (∫ z, liftRatio N r lap z ∂μ) - (∫ z, liftSum N divF z ∂μ) -
        ∫ z, liftSum N divMean z ∂μ := by
  have hdiff : Integrable (fun x => σ * liftRatio N r lap x - liftSum N divF x) μ :=
    (hl.const_mul σ).sub hF
  rw [← integral_add ht hb, ← integral_const_mul, ← integral_sub (hl.const_mul σ) hF,
    ← integral_sub hdiff hK]
  apply integral_congr_ae
  filter_upwards [hr, hpde] with z hz heq
  exact log_product_transport hz heq

end JabinWang
