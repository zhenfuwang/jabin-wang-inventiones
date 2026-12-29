import JabinWang.JFA.Stability
import JabinWang.ParticleKL

/-!
# Finite-particle estimate for Theorem 2

This estimate does not require symmetry. The diffusion error is specified
by a nonnegative majorant for a sum of local quadratic forms. In the
equal-diffusivity case the majorant vanishes identically.
-/

namespace JabinWang.JFA

open MeasureTheory InformationTheory Set
open scoped ENNReal RealInnerProductSpace
noncomputable section

section Diffusion

variable {Y ι V : Type*} [MeasurableSpace Y] [Fintype ι]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {P : ℝ → Measure Y} {U S : ℝ → Y → ι → V} {τ σ T D B : ℝ}

/-- An upper bound on the integrated loss from different diffusivities. -/
def DiffusionControl (P : ℝ → Measure Y) (U S : ℝ → Y → ι → V) (τ σ T D : ℝ) : Prop :=
  ∃ loss : V → V → ℝ, DiffusionBound τ σ loss ∧
    PathIntegrable P (scoreCost loss U S) T ∧ accumulated P (scoreCost loss U S) T ≤ D

theorem control_equal (P : ℝ → Measure Y) (U S : ℝ → Y → ι → V) (hτ : 0 ≤ τ) (T : ℝ) :
    DiffusionControl P U S τ τ T 0 :=
  ⟨_,diffusion_equal hτ,(zero_cost P U S T).1,(zero_cost P U S T).2.le⟩

theorem control_positive (S : ℝ → Y → ι → V) (hτ : 0 < τ) (hσ : 0 < σ)
    (hi : PathIntegrable P (fisher τ U) T) (hb : accumulated P (fisher τ U) T ≤ B) :
    DiffusionControl P U S τ σ T (mismatch τ σ * B) := by
  refine ⟨_,diffusion_positive hτ hσ,?_⟩
  have he : scoreCost (fun (u _ : V) => mismatch τ σ * (τ * ‖u‖ ^ 2)) U S =
      fun s y => mismatch τ σ * fisher τ U s y := by
    funext s y
    simp only [scoreCost, scoreSum, fisher, dissipation, Finset.mul_sum]
  rw [he, accumulated_scale]
  exact ⟨hi.scale _,mul_le_mul_of_nonneg_left hb (mismatch_nonneg hτ.le hσ.le)⟩

theorem control_vanishing (U : ℝ → Y → ι → V) (hτ : 0 ≤ τ)
    (hi : PathIntegrable P (fisher 1 S) T) (hb : accumulated P (fisher 1 S) T ≤ B) :
    DiffusionControl P U S τ 0 T (τ / 4 * B) := by
  refine ⟨_,diffusion_vanishing hτ,?_⟩
  have he : scoreCost (fun (_ s : V) => τ / 4 * ‖s‖ ^ 2) U S =
      fun s y => τ / 4 * fisher 1 S s y := by
    funext s y
    simp only [scoreCost, scoreSum, fisher, dissipation, Finset.mul_sum, one_mul]
  rw [he, accumulated_scale]
  exact ⟨hi.scale _,mul_le_mul_of_nonneg_left hb (by positivity)⟩

end Diffusion

variable {Z X V : Type*} [MeasurableSpace Z] [MeasurableSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  {m : Measure Z} {N : ℕ} {π : Z → X} {K : X → X → V}
  {q : ℝ → Z → ℝ} {S : ℝ → Z → V}
  {p : ℝ → (Fin N → Z) → ℝ} {U : ℝ → (Fin N → Z) → Fin N → V}
  {T t M δ θ τ σ D : ℝ}

/-- Tensor product reference at each time. -/
def tensorRef (N : ℕ) (q : ℝ → Z → ℝ) (t : ℝ) := productDensity N (q t)

/-- Velocity score of the tensor product at each site. -/
def tensorScore (N : ℕ) (S : ℝ → Z → V) (t : ℝ) (z : Fin N → Z) (i : Fin N) :=
  S t (z i)

/-- The expectation of (1.13) under the actual joint law. -/
def particleWork (m : Measure Z) (π : Z → X) (K : X → X → V)
    (p : ℝ → (Fin N → Z) → ℝ) (q : ℝ → Z → ℝ) (S : ℝ → Z → V) (s : ℝ) : ℝ :=
  ∫ z, remainder (laws m q s) π K (S s) z ∂laws (iid m N) p s

abbrev ParticleBalance (m : Measure Z) (π : Z → X) (K : X → X → V)
    (p : ℝ → (Fin N → Z) → ℝ) (q : ℝ → Z → ℝ)
    (U : ℝ → (Fin N → Z) → Fin N → V) (S : ℝ → Z → V) (τ σ T : ℝ) :=
  Balance (iid m N) p (tensorRef N q) U (tensorScore N S) (particleWork m π K p q S) τ σ T

abbrev ParticleTrace (m : Measure Z) (π : Z → X) (K : X → X → V)
    (p : ℝ → (Fin N → Z) → ℝ) (q : ℝ → Z → ℝ)
    (U : ℝ → (Fin N → Z) → Fin N → V) (S : ℝ → Z → V) (τ σ t : ℝ) :=
  BalanceAt (iid m N) p (tensorRef N q) U (tensorScore N S) (particleWork m π K p q S) τ σ t

variable [SecondCountableTopology V] [CompleteSpace V] [SigmaFinite m]
  (hn : 0 < N) (hK : BoundedForce K M) (hq : Reference m π q S δ θ T)
  (hb : ParticleBalance m π K p q U S τ σ T)
  (hd : DiffusionControl (laws (iid m N) p) U (tensorScore N S) τ σ T D)
  (ht : t ∈ Icc 0 T) (he : ParticleTrace m π K p q U S τ σ t)

include hn hK hq hb

theorem particle_work_bound :
    ∀ᵐ s ∂volume.restrict (Icc 0 T), -particleWork m π K p q S s ≤
      rate M δ θ * (entropy (iid m N) p (tensorRef N q) s + 2) := by
  filter_upwards [hb.traces, hq.score, ae_restrict_mem measurableSet_Icc] with s hs hS hst
  have hf := hq.density s hst
  haveI : IsProbabilityMeasure (laws (iid m N) p s) := hs.logs.left.probability
  haveI : IsProbabilityMeasure (laws m q s) := hf.probability
  have hkl : densityKL (iid m N) (p s) (tensorRef N q s) =
      klDiv (laws (iid m N) p s) (iid (laws m q s) N) := by
    rw [laws, laws, ← hf.tensor_law]
    rfl
  have hfin := hs.logs.finite
  rw [hkl] at hfin
  rw [entropy, hkl]
  refine (neg_le_abs _).trans ?_
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans (particle_interaction hK hS.1 hS.2 hn hfin).2

include hd ht he

/-- Quantitative estimate before normalization. -/
theorem theorem2_extensive :
    entropy (iid m N) p (tensorRef N q) t + 2 ≤ Real.exp (rate M δ θ * t) *
      (entropy (iid m N) p (tensorRef N q) 0 + D + 2) := by
  obtain ⟨loss,hl,hi,hD⟩ := hd
  have hr := rate_nonneg hK.nonneg hq.positive hq.one_le
  exact (hb.gronwall hl hi hr ht he (particle_work_bound hn hK hq hb)).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right (add_le_add_left hD _) 2)
      (Real.exp_pos _).le)

/-- The entropy per particle is finite and controlled uniformly in time. -/
theorem theorem2_finite :
    particleKL m (p t) (q t) ≠ ∞ ∧
    (particleKL m (p t) (q t)).toReal + 2 / N ≤ Real.exp (rate M δ θ * t) *
      ((particleKL m (p 0) (q 0)).toReal + D / N + 2 / N) := by
  have h := theorem2_extensive hn hK hq hb hd ht he
  have he' : densityKL (iid m N) (p t) (productDensity N (q t)) ≠ ∞ := he.logs.finite
  constructor
  · unfold particleKL
    exact ENNReal.div_ne_top he' (by exact_mod_cast hn.ne')
  · have hdiv := div_le_div_of_nonneg_right h (by positivity : (0 : ℝ) ≤ N)
    simp only [particleKL, ENNReal.toReal_div, ENNReal.toReal_natCast]
    rw [add_div, mul_div_assoc, add_div, add_div] at hdiv
    exact hdiv

end
end JabinWang.JFA
