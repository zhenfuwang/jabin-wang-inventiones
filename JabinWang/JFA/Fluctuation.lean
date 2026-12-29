import JabinWang.PairEntropy
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The force fluctuation in the kinetic equation

Jabin and Wang, JFA 2016, (1.13). The observation map is the position
projection. Keeping it explicit lets the argument work on a torus or in
Euclidean space, with a general joint position-velocity probability law.
-/

namespace JabinWang.JFA

open MeasureTheory Function
open scoped RealInnerProductSpace

noncomputable section

variable {Z X V : Type*} [MeasurableSpace Z] [MeasurableSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The mean force is the integral against the spatial marginal. -/
def field (μ : Measure Z) (π : Z → X) (K : X → X → V) (x : X) : V :=
  ∫ z, K x (π z) ∂μ

/-- The summand in (1.13), including the chosen representative on the diagonal. -/
def fluctuation (μ : Measure Z) (π : Z → X) (K : X → X → V) (S : Z → V)
    (z w : Z) : ℝ :=
  ⟪S z, K (π z) (π w) - field μ π K (π z)⟫

/-- The extensive random variable in (1.13). Its normalization is 1/N. -/
def remainder (μ : Measure Z) (π : Z → X) (K : X → X → V) (S : Z → V)
    {N : ℕ} (z : Fin N → Z) : ℝ :=
  meanInteraction (fluctuation μ π K S) z

/-- The independent reference law of the particles. -/
abbrev iid (μ : Measure Z) (N : ℕ) := Measure.pi fun _ : Fin N => μ

variable [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  {μ : Measure Z} {π : Z → X} {K : X → X → V} {S : Z → V} {M : ℝ}

/-- A bounded measurable force representative. For a convolution use
K x y = k (x - y) with the value of k at zero fixed separately. -/
structure BoundedForce (K : X → X → V) (M : ℝ) : Prop where
  measurable : Measurable (uncurry K)
  nonneg : 0 ≤ M
  bound : ∀ x y, ‖K x y‖ ≤ M

/-- Integration by parts in velocity makes the logarithmic derivative
orthogonal to every bounded measurable function of position. -/
structure VelocityScore (μ : Measure Z) (π : Z → X) (S : Z → V) : Prop where
  position : Measurable π
  measurable : Measurable S
  integrable : Integrable S μ
  orthogonal : ∀ (b : X → V), Measurable b → (∃ C : ℝ, ∀ x, ‖b x‖ ≤ C) →
    ∫ z, ⟪S z, b (π z)⟫ ∂μ = 0

variable [IsProbabilityMeasure μ]

theorem BoundedForce.field_measurable (h : BoundedForce K M) (hπ : Measurable π) :
    Measurable (field μ π K) := by
  have hm : Measurable (uncurry fun x z => K x (π z)) :=
    h.measurable.comp (measurable_fst.prodMk (hπ.comp measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right.measurable

omit [InnerProductSpace ℝ V] in
theorem BoundedForce.field_integrable (h : BoundedForce K M) (hπ : Measurable π) (x : X) :
    Integrable (fun z => K x (π z)) μ :=
  (integrable_const M).mono'
    (h.measurable.comp (measurable_const.prodMk hπ)).aestronglyMeasurable
    (ae_of_all μ fun z => h.bound x (π z))

omit [BorelSpace V] [SecondCountableTopology V] in
theorem BoundedForce.field_le (h : BoundedForce K M) (π : Z → X) (x : X) :
    ‖field μ π K x‖ ≤ M := by
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := fun z => K x (π z))
    (ae_of_all μ fun z => h.bound x (π z))

omit [BorelSpace V] [SecondCountableTopology V] in
theorem BoundedForce.sub_field_le (h : BoundedForce K M) (π : Z → X) (x y : X) :
    ‖K x y - field μ π K x‖ ≤ 2 * M :=
  (norm_sub_le _ _).trans ((add_le_add (h.bound x y) (h.field_le π x)).trans_eq
    (two_mul M).symm)

omit [BorelSpace V] [SecondCountableTopology V] in
theorem BoundedForce.fluctuation_le (h : BoundedForce K M) (π : Z → X) (S : Z → V)
    (z w : Z) : |fluctuation μ π K S z w| ≤ 2 * M * ‖S z‖ :=
  (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
    (h.sub_field_le π (π z) (π w)) (norm_nonneg (S z))).trans_eq (mul_comm _ _))

theorem fluctuation_measurable (h : BoundedForce K M) (hs : VelocityScore μ π S) :
    Measurable (uncurry (fluctuation μ π K S)) := by
  have hp : Measurable (fun z : Z × Z => π z.1) := hs.position.comp measurable_fst
  have hq : Measurable (fun z : Z × Z => π z.2) := hs.position.comp measurable_snd
  have hb := (h.measurable.comp (hp.prodMk hq)).sub
    ((h.field_measurable (μ := μ) hs.position).comp hp)
  exact continuous_inner.measurable.comp ((hs.measurable.comp measurable_fst).prodMk hb)

/-- The left integral vanishes by velocity integration by parts, whereas
the right integral vanishes by the definition of the spatial convolution. -/
theorem fluctuation_centered [CompleteSpace V] (h : BoundedForce K M) (hs : VelocityScore μ π S) :
    DoubleCentered μ (fluctuation μ π K S) := by
  constructor
  · intro w
    exact hs.orthogonal (fun x => K x (π w) - field μ π K x)
      ((h.measurable.comp (measurable_id.prodMk measurable_const)).sub
        (h.field_measurable hs.position)) ⟨2 * M, fun x => h.sub_field_le π x (π w)⟩
  · intro z
    have hi := h.field_integrable (μ := μ) hs.position (π z)
    unfold fluctuation
    have hsub : Integrable (fun w => K (π z) (π w) - field μ π K (π z)) μ :=
      hi.sub (integrable_const _)
    rw [integral_inner hsub, integral_sub hi (integrable_const _)]
    simp [field]

omit [MeasurableSpace X] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  [IsProbabilityMeasure μ] in
/-- With zero self-force the sum over all labels is exactly the off-diagonal
Liouville drift minus the full Vlasov drift, including at N = 1. -/
theorem remainder_eq {N : ℕ} (hN : 0 < N) (h0 : ∀ x, K x x = 0) (z : Fin N → Z) :
    remainder μ π K S z =
      ∑ i, ⟪S (z i), ((N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, K (π (z i)) (π (z j)))
        - field μ π K (π (z i))⟫ := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  unfold remainder meanInteraction pairSum fluctuation
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := Finset.add_sum_erase Finset.univ (fun j => K (π (z i)) (π (z j))) (Finset.mem_univ i)
  simp only [h0, zero_add] at he
  rw [he]
  simp only [inner_sub_right, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, real_inner_smul_right, inner_sum]
  field_simp

end
end JabinWang.JFA
