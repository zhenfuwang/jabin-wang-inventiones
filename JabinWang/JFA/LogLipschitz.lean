import JabinWang.JFA.SobolevDatum

/-!
# A sufficient condition for the initial Sobolev hypotheses

Bounded positive densities with a Lipschitz logarithm have all the
required exponential score integrals. The conclusion uses the
distributional gradients, including when the density has corners.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section

open scoped NNReal
open Split

private theorem log_difference {x y A C : ℝ} (hx : 0 < x) (hy : 0 < y) (hb : x ≤ A)
    (hc : 0 ≤ C) (hd : Real.log x - Real.log y ≤ C) :
    x - y ≤ A * C := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  have hu := mul_le_mul_of_nonneg_left h hx.le
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ hx.ne'] at hu
  linarith only [hu,mul_le_mul_of_nonneg_left hd hx.le,mul_le_mul_of_nonneg_right hb hc]

section General

variable {E : Type*} [NormedAddCommGroup E] {p : E → ℝ} {A L : ℝ}
    (hp : ∀ x, 0 < p x) (hL : 0 ≤ L)
    (hl : ∀ x y, dist (Real.log (p x)) (Real.log (p y)) ≤ L * dist x y)
include hp hL hl

theorem lipschitz_of_log (hb : ∀ x, p x ≤ A) :
    ∃ D : ℝ≥0, LipschitzWith D p := by
  have hA := (hp 0).le.trans (hb 0)
  have hu (x y : E) : p x - p y ≤ A * L * dist x y := by
    have h := hl x y
    rw [Real.dist_eq] at h
    rw [mul_assoc]
    exact log_difference (hp x) (hp y) (hb x) (by positivity) ((le_abs_self _).trans h)
  refine ⟨⟨A*L,mul_nonneg hA hL⟩,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Real.dist_eq,abs_le]
  have h := hu y x
  rw [dist_comm] at h
  exact ⟨by change -(A*L*dist x y) ≤ _; linarith,hu x y⟩

variable [NormedSpace ℝ E]

theorem relative_fderiv_bound (x : E) : ‖fderiv ℝ p x‖ / p x ≤ L := by
  by_cases h : DifferentiableAt ℝ p x
  · have hg : LipschitzWith (⟨L,hL⟩ : ℝ≥0) (fun z => Real.log (p z)) :=
      LipschitzWith.of_dist_le_mul hl
    have hu := norm_fderiv_le_of_lipschitz ℝ hg (x₀ := x)
    rw [(h.hasFDerivAt.log (hp x).ne').fderiv,norm_smul,norm_inv,
      Real.norm_of_nonneg (hp x).le,← div_eq_inv_mul] at hu
    exact hu
  rw [fderiv_zero_of_not_differentiableAt h,norm_zero,zero_div]
  exact hL

end General

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {N d : ℕ} {M τ T L A k δ θ : ℝ} {K : V → V → V}
    {p f g : Phase V → ℝ} {q : ℝ → Phase V → ℝ} {W : Phase V → Phase V}
    {e : OrthonormalBasis (Fin d) ℝ V} {dx dv : Measure V} {μ : Measure (Phase V)}
    {ν : Measure (Phase V)} {X G : Phase V → V}
def initialX (f : Phase V → ℝ) (z : Phase V) := dxVector (fderiv ℝ f z)
def initialG (f : Phase V → ℝ) (z : Phase V) := dvVector (fderiv ℝ f z)

omit [MeasurableSpace V] [BorelSpace V] in
theorem scoreSize_eq (f : Phase V → ℝ) (z : Phase V) :
    scoreSize f (initialX f) (initialG f) z = ‖fderiv ℝ f z‖ / f z := by
  rw [differential_norm]
  rfl


variable [ν.IsAddHaarMeasure]

theorem SobolevDatum.of_log_lipschitz (hf : Density μ f) (hp : ∀ x, 0 < f x)
    (hb : ∀ x, f x ≤ A) (hL : 0 ≤ L)
    (hl : ∀ x y, dist (Real.log (f x)) (Real.log (f y)) ≤ L * dist x y)
    (hd : 0 < δ) :
    SobolevDatum μ ν f (initialX f) (initialG f) δ := by
  obtain ⟨D,hD⟩ := lipschitz_of_log hp hL hl hb
  have hx : Measurable (initialX f) := (dx_continuous V).measurable.comp (measurable_fderiv ℝ _)
  have hv : Measurable (initialG f) := (dv_continuous V).measurable.comp (measurable_fderiv ℝ _)
  have hu (z) : ‖initialX f z‖ + ‖initialG f z‖ ≤ (D : ℝ) :=
    (differential_norm _).symm.le.trans (norm_fderiv_le_of_lipschitz ℝ hD)
  refine ⟨hf,memLp_top_of_bound hf.measurable.aestronglyMeasurable A
    (ae_of_all _ fun x => (Real.norm_of_nonneg (hf.nonneg x)).le.trans (hb x)),
    memLp_top_of_bound hx.aestronglyMeasurable D (ae_of_all _ fun z =>
      (le_add_of_nonneg_right (norm_nonneg _)).trans (hu z)),
    memLp_top_of_bound hv.aestronglyMeasurable D (ae_of_all _ fun z =>
      (le_add_of_nonneg_left (norm_nonneg _)).trans (hu z)),?_,?_,hd,?_⟩
  · intro v
    simp only [initialX,dx_pair]
    exact weak_differential hD _
  · intro v
    simp only [initialG,dv_pair]
    exact weak_differential hD _
  · have hm : Measurable (scoreSize f (initialX f) (initialG f)) :=
      (hx.norm.add hv.norm).div hf.measurable
    refine (hf.integrable.mul_const (Real.exp (δ * L))).mono'
      (hf.measurable.mul (measurable_const.mul hm).exp).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hf.nonneg z) (Real.exp_pos _).le),scoreSize_eq]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (relative_fderiv_bound hp hL hl z) hd.le)) (hf.nonneg z)

end
end JabinWang.JFA
