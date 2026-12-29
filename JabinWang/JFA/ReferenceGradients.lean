import JabinWang.JFA.InitialGradient

/-!
# Weak phase gradients and the velocity score of the constructed path

The totalized quotient sets the score to zero on vacuum. The product
with the density recovers the full velocity gradient everywhere.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {N d : ℕ} {M τ T L A k δ θ : ℝ} {K : V → V → V}
    {p f g : Phase V → ℝ} {q : ℝ → Phase V → ℝ} {W : Phase V → Phase V}
    {e : OrthonormalBasis (Fin d) ℝ V} {dx dv : Measure V} {μ : Measure (Phase V)}
    {ν : Measure (Phase V)} {X G : Phase V → V}
open scoped RealInnerProductSpace
variable (h : EnergyPath μ W p q τ T L A δ θ)

def positionGradient (q : ℝ → Phase V → ℝ) (w : Point V) :=
  dxVector (fderiv ℝ (q w.1) w.2)

def velocityPartial (q : ℝ → Phase V → ℝ) (w : Point V) :=
  dvVector (fderiv ℝ (q w.1) w.2)

def velocityScore (q : ℝ → Phase V → ℝ) (t : ℝ) (z : Phase V) :=
  (q t z)⁻¹ • velocityPartial q (t,z)

namespace EnergyPath
include h

theorem position_measurable : Measurable (positionGradient q) :=
  (dx_continuous V).measurable.comp (measurable_fderiv_with_param ℝ h.joint)

theorem velocity_measurable : Measurable (velocityPartial q) :=
  (dv_continuous V).measurable.comp (measurable_fderiv_with_param ℝ h.joint)

theorem score_measurable : Measurable (Function.uncurry (velocityScore q)) :=
  h.joint.measurable.inv.smul h.velocity_measurable

omit [BorelSpace V] in
theorem recover (w : Point V) :
    velocityGradient q (velocityScore q) w = velocityPartial q w := by
  by_cases hz : q w.1 w.2 = 0
  · have hd := zero_derivative (h.regular w.1).nonneg hz
    simp [velocityGradient,velocityPartial,hz,hd,dvVector]
  exact smul_inv_smul₀ hz _

omit [BorelSpace V] in
theorem sum_norm (t : ℝ) (z : Phase V) :
    ‖positionGradient q (t,z)‖ + ‖velocityGradient q (velocityScore q) (t,z)‖ =
      ‖fderiv ℝ (q t) z‖ := by
  rw [h.recover]
  exact (differential_norm _).symm

omit [BorelSpace V] in
theorem length (t : ℝ) (z : Phase V) :
    scoreSize (q t) (fun y => positionGradient q (t,y))
      (fun y => velocityGradient q (velocityScore q) (t,y)) z =
      ‖fderiv ℝ (q t) z‖ / q t z := by
  rw [scoreSize,h.sum_norm]

omit [BorelSpace V] in
theorem velocity_le (t : ℝ) (z : Phase V) :
    ‖velocityScore q t z‖ ≤ ‖fderiv ℝ (q t) z‖ / q t z := by
  have hs := h.sum_norm t z
  rw [h.recover] at hs
  rw [velocityScore,norm_smul,norm_inv,Real.norm_of_nonneg ((h.regular t).nonneg z),
    ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right ((le_add_of_nonneg_left (norm_nonneg _)).trans_eq hs)
    ((h.regular t).nonneg z)

omit [BorelSpace V] in
theorem uniform : ∃ B ≥ 0, ∀ w : Point V, q w.1 w.2 ≤ B ∧
    ‖positionGradient q w‖ ≤ B ∧ ‖velocityGradient q (velocityScore q) w‖ ≤ B := by
  refine ⟨max A L,(h.regular 0).positive.trans (le_max_right _ _),fun ⟨t,z⟩ => ?_⟩
  have hb := (h.sum_norm t z).le.trans ((h.regular t).derivative_bound z)
  exact ⟨((h.regular t).bounded z).trans (le_max_left _ _),
    ((le_add_of_nonneg_right (norm_nonneg _)).trans hb).trans (le_max_right _ _),
    ((le_add_of_nonneg_left (norm_nonneg _)).trans hb).trans (le_max_right _ _)⟩

variable [ν.IsAddHaarMeasure]

theorem dx_weak (t : ℝ) (v : V) :
    WeakPartial ν (q t) (fun z => ⟪positionGradient q (t,z),v⟫) (v,0) := by
  simp only [positionGradient,dx_pair]
  exact weak_differential (LipschitzWith.of_dist_le_mul
    (K := ⟨L,(h.regular t).positive⟩) (h.regular t).lip) _

theorem dv_weak (t : ℝ) (v : V) :
    WeakPartial ν (q t) (fun z => q t z * ⟪velocityScore q t z,v⟫) (0,v) := by
  have he z : q t z * ⟪velocityScore q t z,v⟫ = fderiv ℝ (q t) z (0,v) := by
    rw [← real_inner_smul_left]
    change ⟪velocityGradient q (velocityScore q) (t,z),v⟫ = _
    rw [h.recover]
    exact dv_pair _ _
  simp_rw [he]
  exact weak_differential (LipschitzWith.of_dist_le_mul
    (K := ⟨L,(h.regular t).positive⟩) (h.regular t).lip) _

end EnergyPath

end
end JabinWang.JFA.Split
