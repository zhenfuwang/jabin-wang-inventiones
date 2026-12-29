import JabinWang.JFA.ScoreFisher
import JabinWang.JFA.ClosedKL

/-!
# Transport cancellation with rough coefficients

A weak derivative can be paired with a smooth multiplier constant in
its direction. In the velocity directions, bounded measurable functions
of position are also allowed, by approximation in the position variable
alone. The force therefore need not have any classical derivative.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ContDiff Topology
noncomputable section

variable {Y : Type*} [MeasurableSpace Y] {m : Measure Y} {f g : Y → ℝ}

/-- A mean-zero integrand, including absolute integrability. -/
structure Vanishes (m : Measure Y) (f : Y → ℝ) : Prop where
  integrable : Integrable f m
  zero : (∫ y, f y ∂m) = 0

theorem Vanishes.add (hf : Vanishes m f) (hg : Vanishes m g) :
    Vanishes m (fun y => f y + g y) :=
  ⟨hf.integrable.add hg.integrable,by rw [integral_add hf.integrable hg.integrable,hf.zero,
    hg.zero,add_zero]⟩

theorem Vanishes.sum {ι : Type*} [Fintype ι] {F : ι → Y → ℝ}
    (h : ∀ i, Vanishes m (F i)) : Vanishes m (fun y => ∑ i, F i y) := by
  refine ⟨integrable_finset_sum _ fun i _ => (h i).integrable,?_⟩
  rw [integral_finset_sum _ (fun i _ => (h i).integrable)]
  exact Finset.sum_eq_zero fun i _ => (h i).zero

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [BorelSpace Y] {v : Y} {a ψ : Y → ℝ}

/-- The integrand in the weak directional identity. -/
def testDiv (f g ψ : Y → ℝ) (v : Y) (y : Y) :=
  f y * fderiv ℝ ψ y v + g y * ψ y

theorem weak_div (hf : LocallyIntegrable f m) (hg : LocallyIntegrable g m)
    (hw : WeakPartial m f g v) (hd : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) :
    Vanishes m (testDiv f g ψ v) := by
  have hi : Integrable (fun y => f y * fderiv ℝ ψ y v) m :=
    hf.integrable_smul_right_of_hasCompactSupport
      ((hd.continuous_fderiv (by simp)).clm_apply continuous_const) (hs.fderiv_apply ℝ _)
  have hj : Integrable (fun y => g y * ψ y) m :=
    hg.integrable_smul_right_of_hasCompactSupport hd.continuous hs
  exact ⟨hi.add hj,by unfold testDiv; rw [integral_add hi hj,hw ψ hd hs,neg_add_cancel]⟩

theorem tangent_div (hf : LocallyIntegrable f m) (hg : LocallyIntegrable g m)
    (hw : WeakPartial m f g v) (hd : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ)
    (ha : ContDiff ℝ ∞ a) (hz : ∀ y, fderiv ℝ a y v = 0) :
    Vanishes m (fun y => a y * testDiv f g ψ v y) := by
  have he : (fun y => a y * testDiv f g ψ v y) = testDiv f g (a*ψ) v := by
    funext y
    unfold testDiv
    rw [((ha.differentiable (by simp) y).hasFDerivAt.mul
      (hd.differentiable (by simp) y).hasFDerivAt).fderiv]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
      Pi.mul_apply,hz]
    ring
  rw [he]
  exact weak_div hf hg hw (ha.mul hd) hs.mul_left

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] [FiniteDimensional ℝ V]
  {dx dv : Measure V} [dx.IsAddHaarMeasure]
  {p q φ : Phase V → ℝ} {b : V → ℝ} {u : V} {B : ℝ}

theorem spatial_multiplier (hp : LocallyIntegrable p (dx.prod dv))
    (hq : LocallyIntegrable q (dx.prod dv)) (hw : WeakPartial (dx.prod dv) p q (0,u))
    (hd : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (hm : Measurable b) (hb : ∀ x, |b x| ≤ B) :
    Vanishes (dx.prod dv) (fun z => b z.1 * testDiv p q φ (0,u) z) := by
  let F := testDiv p q φ (0,u)
  have hi : Integrable F (dx.prod dv) := (weak_div hp hq hw hd hs).integrable
  refine ⟨hi.bdd_mul (hm.comp measurable_fst).aestronglyMeasurable ⟨B,fun z => hb z.1⟩,?_⟩
  obtain ⟨χ,hχ,hc,hl⟩ := compact_approximation (ν := dx) hm hb
  have hz (n) : Vanishes (dx.prod dv) (fun z => χ n z.1 * F z) := by
    refine tangent_div hp hq hw hd hs ((hχ n).1.comp contDiff_fst) (fun z => ?_)
    change fderiv ℝ (χ n ∘ Prod.fst) z (0,u) = 0
    rw [(((hχ n).1.differentiable (by simp) z.1).hasFDerivAt.comp z hasFDerivAt_fst).fderiv]
    simp
  have ht : Tendsto (fun n => ∫ z, χ n z.1 * F z ∂dx.prod dv) atTop
      (𝓝 (∫ z, b z.1 * F z ∂dx.prod dv)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => B * ‖F z‖)
      (fun n => ((hχ n).1.continuous.comp continuous_fst).aestronglyMeasurable.mul hi.1)
      (hi.norm.const_mul B) (fun n => ae_of_all _ fun z => ?_) ?_
    · rw [norm_mul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hc _ _) (norm_nonneg _)
    · exact (Measure.quasiMeasurePreserving_fst.ae hl).mono fun z hh => hh.mul_const _
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr'
    (Eventually.of_forall fun n => (hz n).zero.symm))

end
end JabinWang.JFA
