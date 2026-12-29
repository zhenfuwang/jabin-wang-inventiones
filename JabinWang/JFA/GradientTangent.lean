import JabinWang.JFA.DirectionalLimit

/-!
# Affine lower bounds for the exponential integral

Use a bounded slope and a measurable norming direction on a set
of finite measure. No quotient of approximate gradients is passed
to the limit.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open JabinWang.Existence
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {N d : ℕ} {M τ T L A k h δ θ : ℝ} {K : V → V → V}
    {p f g : Phase V → ℝ} {q : ℝ → Phase V → ℝ} {W : Phase V → Phase V}
    {e : OrthonormalBasis (Fin d) ℝ V} {dx dv : Measure V} {μ : Measure (Phase V)}
variable {I : Type*} {l : Filter I} {u : I → Phase V → ℝ}
    {S : Set (Phase V)} {C : ℝ} {v : Phase V → Phase V}

def direction (p : Phase V → ℝ) (z : Phase V) := steepest (fderiv ℝ p z)
def slopeAt (δ : ℝ) (p : Phase V → ℝ) (z : Phase V) := δ * ‖fderiv ℝ p z‖ / p z

theorem direction_measurable (p : Phase V → ℝ) : Measurable (direction p) :=
  steepest_measurable.comp (measurable_fderiv ℝ p)

omit [MeasurableSpace V] [BorelSpace V] in
theorem direction_bound (p : Phase V → ℝ) (z : Phase V) : ‖direction p z‖ ≤ 1 :=
  steepest_bound _

omit [MeasurableSpace V] [BorelSpace V] in
theorem direction_value (p : Phase V → ℝ) (z : Phase V) :
    fderiv ℝ p z (direction p z) = ‖fderiv ℝ p z‖ :=
  (steepest_value _).trans (differential_norm _).symm

theorem slopeAt_measurable (δ : ℝ) (hp : Measurable p) : Measurable (slopeAt δ p) :=
  (measurable_const.mul (measurable_fderiv ℝ p).norm).div hp

def affineCost (a b p : Phase V → ℝ) (v : Phase V → Phase V) (z : Phase V) :=
  p z * a z + fderiv ℝ p z (v z) * b z

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem affine_lower (hn : ∀ z, 0 ≤ p z) (hv : ∀ z, ‖v z‖ ≤ 1) (hd : 0 ≤ δ)
    (r : Phase V → ℝ) (z : Phase V) :
    affineCost (fun z => Real.exp (r z) * (1-r z)) (fun z => Real.exp (r z) * δ)
      p v z ≤ energy δ p z := by
  have h : fderiv ℝ p z (v z) ≤ ‖fderiv ℝ p z‖ :=
    (le_abs_self _).trans (by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ p z).le_opNorm _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (hv z)))
  refine le_trans ?_ (expCost_tangent (r := δ * ‖fderiv ℝ p z‖) (hn z)
    (fun hz => mul_eq_zero_of_right δ ((congrArg norm (zero_derivative hn hz)).trans norm_zero)) (r z))
  unfold affineCost
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right h
    (mul_nonneg (Real.exp_pos _).le hd))).trans_eq (by ring)

omit [MeasurableSpace V] [BorelSpace V] in
theorem affine_exact (hn : ∀ z, 0 ≤ p z) (δ : ℝ) :
    affineCost (fun z => Real.exp (slopeAt δ p z) * (1-slopeAt δ p z))
      (fun z => Real.exp (slopeAt δ p z) * δ) p (direction p) = energy δ p := by
  funext z
  unfold affineCost energy slopeAt
  rw [direction_value,expCost_exact (fun hz => mul_eq_zero_of_right δ ((congrArg norm (zero_derivative hn hz)).trans norm_zero))]
  ring

variable {a b : Phase V → ℝ}

theorem affine_integral (hp : Regular μ W L A p) (hv : Measurable v) (hb : ∀ z, ‖v z‖ ≤ 1)
    [IsFiniteMeasure (μ.restrict S)] (ha : MemLp a ⊤ (μ.restrict S))
    (hc : MemLp b ⊤ (μ.restrict S)) :
    IntegrableOn (affineCost a b p v) S μ ∧
    (∫ z in S, affineCost a b p v z ∂μ) =
      (∫ z in S, p z * a z ∂μ) + ∫ z in S, fderiv ℝ p z (v z) * b z ∂μ := by
  have hi : Integrable (fun z => p z * a z) (μ.restrict S) :=
    hp.integrable.integrableOn.mul_of_top_left ha
  have hj : Integrable (fun z => fderiv ℝ p z (v z) * b z) (μ.restrict S) :=
    ((hp.directional hv hb _).integrable le_top).mul_of_top_left hc
  exact ⟨hi.add hj,integral_add hi hj⟩

theorem LocalWeak.affine (hw : LocalWeak μ l u p)
    (hu : ∀ i, Regular μ W L A (u i)) (hp : Regular μ W L A p)
    (hs : MeasurableSet S) (hd : Bornology.IsBounded S) [IsFiniteMeasure (μ.restrict S)]
    (hv : Measurable v) (hb : ∀ z, ‖v z‖ ≤ 1)
    (ha : MemLp a ⊤ (μ.restrict S)) (hc : MemLp b ⊤ (μ.restrict S)) :
    Tendsto (fun i => ∫ z in S, affineCost a b (u i) v z ∂μ) l
      (𝓝 (∫ z in S, affineCost a b p v z ∂μ)) := by
  simp_rw [fun i => (affine_integral (hu i) hv hb ha hc).2,(affine_integral hp hv hb ha hc).2]
  exact (hw.density S hs hd a ha).add (hw.derivative S hs hd v hv hb b hc)


end
end JabinWang.JFA.Split
