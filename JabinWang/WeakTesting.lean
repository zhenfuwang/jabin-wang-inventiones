import JabinWang.FisherTime
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Extending weak tests in the Liouville equation

The weak equation is imposed on a class of admissible tests. Endpoint
traces and time derivatives pass to the limit in weighted L¹. The diffusion
pairing uses weighted L² convergence of the spatial gradients and the
continuity of the L² inner product. The drift can be a distributional
pairing, so its convergence is tracked separately.
-/

namespace JabinWang
open MeasureTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

/-- Strong convergence with membership of every term and of the limit. -/
structure LpApproximation {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    (μ : Measure Ω) (p : ℝ≥0∞) (g : ℕ → Ω → F) (f : Ω → F) : Prop where
  terms : ∀ n, MemLp (g n) p μ
  limit : MemLp f p μ
  converges : Tendsto (fun n => eLpNorm (g n - f) p μ) atTop (𝓝 0)

section Limit
variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem LpApproximation.const {F : Type*} [NormedAddCommGroup F]
    {p : ℝ≥0∞} {f : Ω → F} (hf : MemLp f p μ) :
    LpApproximation μ p (fun _ => f) f :=
  ⟨fun _ => hf, hf, by simp⟩

/-- A bounded coefficient preserves strong convergence, also for
the L¹ second-derivative terms in a distributional drift pairing. -/
theorem LpApproximation.smul_of_bounded {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ≥0∞} {g : ℕ → Ω → F} {f : Ω → F} {b : Ω → ℝ}
    (h : LpApproximation μ p g f) (hb : MemLp b ∞ μ) :
    LpApproximation μ p (fun n => b • g n) (b • f) := by
  refine ⟨fun n => (h.terms n).smul hb, h.limit.smul hb, ?_⟩
  have hlim := ENNReal.Tendsto.const_mul h.converges (Or.inr hb.eLpNorm_ne_top)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le _) (fun n => ?_)
  rw [← smul_sub]
  exact eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm p ((h.terms n).sub h.limit).1 b

theorem LpApproximation.integral {g : ℕ → Ω → ℝ} {f : Ω → ℝ}
    (h : LpApproximation μ 1 g f) :
    Tendsto (fun n => ∫ x, g n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
  tendsto_integral_of_L1' f (memLp_one_iff_integrable.mp h.limit)
    (Eventually.of_forall fun n => memLp_one_iff_integrable.mp (h.terms n)) h.converges

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem inner_toLp_eq {a b : Ω → E} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    ⟪ha.toLp a, hb.toLp b⟫ = ∫ x, ⟪a x, b x⟫ ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with x hx hy
  rw [hx, hy]

/-- Pairing with a fixed square-integrable field is continuous in L². -/
theorem LpApproximation.integral_inner {g : ℕ → Ω → E} {f a : Ω → E}
    (h : LpApproximation μ 2 g f) (ha : MemLp a 2 μ) :
    Tendsto (fun n => ∫ x, ⟪a x, g n x⟫ ∂μ) atTop (𝓝 (∫ x, ⟪a x, f x⟫ ∂μ)) := by
  have hLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g h.terms f h.limit).mpr h.converges
  have hfixed : Tendsto (fun _ : ℕ => ha.toLp a) atTop (𝓝 (ha.toLp a)) := tendsto_const_nhds
  simpa only [inner_toLp_eq] using hfixed.inner (𝕜 := ℝ) hLp

/-- The diffusion contribution in the weak test has a finite sum over particles. -/
theorem tendsto_scoreCross {N : ℕ} {u v : Fin N → Ω → E} {w : ℕ → Fin N → Ω → E}
    (hu : ∀ i, MemLp (u i) 2 μ)
    (hw : ∀ i, LpApproximation μ 2 (fun n => w n i) (v i)) :
    Tendsto (fun n => scoreCross μ u (w n)) atTop (𝓝 (scoreCross μ u v)) :=
  tendsto_finset_sum _ (fun i _ => (hw i).integral_inner (hu i))

/-- Sufficient conditions for drift convergence after integration by parts.
The first term pairs the gradient against a fixed square-integrable field.
The correction pairs the derivatives of the gradients with bounded potentials. -/
theorem tendsto_drift_of_bounded_potentials {N : ℕ} {ι : Type*} [Fintype ι]
    {b v : Fin N → Ω → E} {w : ℕ → Fin N → Ω → E}
    {V H : ι → Ω → ℝ} {U : ℕ → ι → Ω → ℝ}
    (hb : ∀ i, MemLp (b i) 2 μ) (hV : ∀ i, MemLp (V i) ∞ μ)
    (hw : ∀ i, LpApproximation μ 2 (fun n => w n i) (v i))
    (hU : ∀ i, LpApproximation μ 1 (fun n => U n i) (H i)) :
    Tendsto (fun n => scoreCross μ b (w n) - ∑ i, ∫ x, V i x * U n i x ∂μ) atTop
      (𝓝 (scoreCross μ b v - ∑ i, ∫ x, V i x * H i x ∂μ)) := by
  refine (tendsto_scoreCross hb hw).sub (tendsto_finset_sum _ fun i _ => ?_)
  exact ((hU i).smul_of_bounded (hV i)).integral

end Limit

/-- The value, time derivative and spatial gradients of a test. The
admissible class specifies which triples represent genuine test functions. -/
structure TestData (Y E : Type*) (N : ℕ) where
  value : ℝ → Y → ℝ
  dt : ℝ × Y → ℝ
  grad : Fin N → ℝ × Y → E

variable {Y E : Type*} [MeasurableSpace Y] {N : ℕ}

/-- Endpoint pairing of a density with a scalar test. -/
noncomputable def weakPairing (ν : Measure Y) (ρ φ : Y → ℝ) : ℝ :=
  ∫ x, ρ x * φ x ∂ν

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Weak form of (6) at a fixed endpoint. The drift acts on the test,
allowing its singular part to be specified by duality. -/
def WeakTesting (ν : Measure Y) (ρ : ℝ → Y → ℝ) (u : Fin N → ℝ × Y → E)
    (σN s : ℝ) (A : TestData Y E N → Prop) (drift : TestData Y E N → ℝ) : Prop :=
  ∀ T, A T → weakPairing ν (ρ s) (T.value s) - weakPairing ν (ρ 0) (T.value 0) =
    (∫ z, T.dt z ∂particleLaw ν ρ s) + drift T - σN * scoreCross (particleLaw ν ρ s) u T.grad

/-- Approximation by admissible tests in the norms of the weak equation.
No differentiability of the particle density is needed for this passage. -/
def TestApproximation (ν : Measure Y) (ρ : ℝ → Y → ℝ) (s : ℝ)
    (A : TestData Y E N → Prop) (drift : TestData Y E N → ℝ) (T : TestData Y E N) : Prop :=
  ∃ S : ℕ → TestData Y E N, (∀ n, A (S n)) ∧
    LpApproximation ν 1 (fun n x => ρ s x * (S n).value s x) (fun x => ρ s x * T.value s x) ∧
    LpApproximation ν 1 (fun n x => ρ 0 x * (S n).value 0 x) (fun x => ρ 0 x * T.value 0 x) ∧
    LpApproximation (particleLaw ν ρ s) 1 (fun n => (S n).dt) T.dt ∧
    (∀ i, LpApproximation (particleLaw ν ρ s) 2 (fun n => (S n).grad i) (T.grad i)) ∧
    Tendsto (fun n => drift (S n)) atTop (𝓝 (drift T))

variable {ν : Measure Y} {ρ : ℝ → Y → ℝ} {u : Fin N → ℝ × Y → E} {σN s : ℝ}
  {A : TestData Y E N → Prop} {drift : TestData Y E N → ℝ} {T : TestData Y E N}

omit [InnerProductSpace ℝ E] in
/-- A test already in the admissible class can be approximated by itself. -/
theorem TestApproximation.of_admissible (hA : A T)
    (hs : Integrable (fun x => ρ s x * T.value s x) ν)
    (h0 : Integrable (fun x => ρ 0 x * T.value 0 x) ν)
    (hdt : Integrable T.dt (particleLaw ν ρ s))
    (hgrad : ∀ i, MemLp (T.grad i) 2 (particleLaw ν ρ s)) :
    TestApproximation ν ρ s A drift T :=
  ⟨fun _ => T, fun _ => hA, .const (memLp_one_iff_integrable.mpr hs),
    .const (memLp_one_iff_integrable.mpr h0), .const (memLp_one_iff_integrable.mpr hdt),
    fun i => .const (hgrad i), tendsto_const_nhds⟩

/-- The endpoint identity extends from the admissible class to its closure. -/
theorem WeakTesting.extend (h : WeakTesting ν ρ u σN s A drift)
    (hu : ∀ i, MemLp (u i) 2 (particleLaw ν ρ s)) (hT : TestApproximation ν ρ s A drift T) :
    weakPairing ν (ρ s) (T.value s) - weakPairing ν (ρ 0) (T.value 0) =
      (∫ z, T.dt z ∂particleLaw ν ρ s) + drift T - σN * scoreCross (particleLaw ν ρ s) u T.grad := by
  obtain ⟨S, hA, hs, h0, hdt, hgrad, hD⟩ := hT
  have hdiff := tendsto_scoreCross (w := fun n => (S n).grad) hu hgrad
  have hr := (hdt.integral.add hD).sub (hdiff.const_mul σN)
  exact tendsto_nhds_unique_of_eventuallyEq (hs.integral.sub h0.integral) hr
    (Eventually.of_forall fun n => h (S n) (hA n))

end JabinWang
