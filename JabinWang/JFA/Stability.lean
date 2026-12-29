import JabinWang.JFA.EntropyTrace
import JabinWang.JFA.InteractionEntropy

/-!
# Theorem 1 at entropy traces

The velocity cancellation and (1.8) suffice to close the comparison with
the nonlinear mean field. No restriction on the size of the initial
relative entropy is needed.
-/

namespace JabinWang.JFA

open MeasureTheory InformationTheory Set
open scoped ENNReal RealInnerProductSpace

noncomputable section

variable {Z X V : Type*} [MeasurableSpace Z] [MeasurableSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  {m : Measure Z} {π : Z → X} {K : X → X → V} {p q : ℝ → Z → ℝ}
  {U S : ℝ → Z → V} {T t M δ θ σ : ℝ}

/-- Probability, velocity integration by parts, and a uniform bound (1.8).
The score bounds are only used at almost every time. -/
structure Reference (m : Measure Z) (π : Z → X) (q : ℝ → Z → ℝ) (S : ℝ → Z → V)
    (δ θ T : ℝ) : Prop where
  density : ∀ t ∈ Icc 0 T, Density m (q t)
  positive : 0 < δ
  one_le : 1 ≤ θ
  score : ∀ᵐ t ∂volume.restrict (Icc 0 T), VelocityScore (laws m q t) π (S t) ∧
    ExponentialBound (laws m q t) (fun z => ‖S t z‖) δ θ

/-- The velocity score hypothesis can be read distributionally. -/
theorem reference_of_weakVelocity [FiniteDimensional ℝ V]
    {dx : Measure X} {dv : Measure V} [SigmaFinite dx] [SigmaFinite dv]
    {f : ℝ → X × V → ℝ} {A : ℝ → X × V → V}
    (hf : ∀ t ∈ Icc 0 T, Density (dx.prod dv) (f t)) (hd : 0 < δ) (ht : 1 ≤ θ)
    (hw : ∀ᵐ t ∂volume.restrict (Icc 0 T), WeakVelocity dx dv (f t) (A t) ∧
      ExponentialBound (laws (dx.prod dv) f t) (fun z => ‖A t z‖) δ θ) :
    Reference (dx.prod dv) Prod.fst f A δ θ T := by
  refine ⟨hf,hd,ht,?_⟩
  filter_upwards [hw, ae_restrict_mem measurableSet_Icc] with s hs hst
  exact ⟨hs.1.score_of_exponential (hf s hst) hs.2, hs.2⟩

/-- The one-site version of a configuration score. -/
def singleScore (S : ℝ → Z → V) (t : ℝ) (z : Z) (_ : Unit) := S t z

/-- Work against the difference of the nonlinear Vlasov fields. -/
def vlasovWork (m : Measure Z) (π : Z → X) (K : X → X → V)
    (p q : ℝ → Z → ℝ) (S : ℝ → Z → V) (s : ℝ) : ℝ :=
  ∫ z, ⟪S s z, field (laws m p s) π K (π z) - field (laws m q s) π K (π z)⟫
    ∂laws m p s

variable [SecondCountableTopology V] [CompleteSpace V]
  (hK : BoundedForce K M) (hq : Reference m π q S δ θ T)
  (hσ : 0 ≤ σ) (hb : Balance m p q (singleScore U) (singleScore S)
    (vlasovWork m π K p q S) σ σ T)
  (ht : t ∈ Icc 0 T) (he : BalanceAt m p q (singleScore U) (singleScore S)
    (vlasovWork m π K p q S) σ σ t)

include hK hq hσ hb ht he

/-- Weak-strong stability in the form of Theorem 1. Both sides are finite.
The explicit rate is given in rate_eq. -/
theorem theorem1_balance :
    densityKL m (p t) (q t) ≠ ∞ ∧
    (densityKL m (p t) (q t)).toReal ≤
      Real.exp (rate M δ θ * t) * (densityKL m (p 0) (q 0)).toReal := by
  have hr := rate_nonneg hK.nonneg hq.positive hq.one_le
  obtain ⟨hi,hz⟩ := zero_cost (laws m p) (singleScore U) (singleScore S) T
  have hw : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      -vlasovWork m π K p q S s ≤ rate M δ θ * (entropy m p q s + 0) := by
    filter_upwards [hb.traces, hq.score] with s hs hS
    haveI : IsProbabilityMeasure (laws m p s) := hs.logs.left.probability
    haveI : IsProbabilityMeasure (laws m q s) := hs.logs.right.probability
    have hd : klDiv (laws m p s) (laws m q s) ≠ ∞ := hs.logs.finite
    rw [add_zero]
    exact (neg_le_abs _).trans (vlasov_interaction hK hS.1 hS.2 hd)
  have h := hb.gronwall (diffusion_equal hσ) hi hr ht he hw
  rw [hz, add_zero, add_zero, add_zero] at h
  exact ⟨he.logs.finite,h⟩

theorem uniqueness_balance [SigmaFinite m] (hi : p 0 =ᵐ[m] q 0) : p t =ᵐ[m] q t := by
  obtain ⟨hf,hle⟩ := theorem1_balance hK hq hσ hb ht he
  have h := hb.initial
  have hz := (densityKL_eq_zero_iff h.left.ae_nonneg h.right.ae_nonneg
    h.left.mass h.right.mass).mpr hi
  rw [hz, ENNReal.toReal_zero, mul_zero] at hle
  have heq := he.logs
  apply (densityKL_eq_zero_iff heq.left.ae_nonneg heq.right.ae_nonneg
    heq.left.mass heq.right.mass).mp
  exact (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hle ENNReal.toReal_nonneg) |>.resolve_right hf

end
end JabinWang.JFA
