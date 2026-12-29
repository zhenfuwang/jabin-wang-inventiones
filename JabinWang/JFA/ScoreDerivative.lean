import JabinWang.JFA.CurrentScore
import JabinWang.JFA.SimultaneousTests

/-!
# From the basis components of a limiting current to a weak score
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open scoped RealInnerProductSpace ContDiff Topology ENNReal

variable {Y ι V : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y] {m : Measure Y}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {d : ℕ}
  (e : OrthonormalBasis (Fin d) ℝ V)

omit [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] in
theorem compact_top {f : Y → ℝ} (hc : Continuous f) (hs : HasCompactSupport f) :
    MemLp f ∞ m := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hc
  exact memLp_top_of_bound hc.aestronglyMeasurable C (ae_of_all _ hC)

omit [FiniteDimensional ℝ Y] in
theorem combine_partial {p : Y → ℝ} {g : Fin d → Y → ℝ} {A : Y → V}
    (D : V →ₗ[ℝ] Y) (hp : Integrable p m) (hg : ∀ j, Integrable (g j) m)
    (he : ∀ j, ∀ᵐ y ∂m, g j y = p y * ⟪A y,e j⟫)
    (hw : ∀ j, WeakPartial m p (g j) (D (e j))) (a : V) :
    WeakPartial m p (fun y => p y * ⟪A y,a⟫) (D a) := by
  intro φ hd hs
  let f := fun j y => p y * fderiv ℝ φ y (D (e j))
  let u := fun j y => g j y * φ y
  let c := fun j => ⟪e j,a⟫
  have hf j : Integrable (f j) m := hp.mul_of_top_left (compact_top
    ((hd.continuous_fderiv (by simp)).clm_apply continuous_const) (hs.fderiv_apply ℝ _))
  have hu j : Integrable (u j) m := (hg j).mul_of_top_left (compact_top hd.continuous hs)
  have h1 y : p y * fderiv ℝ φ y (D a) = ∑ j, c j * f j y := by
    have hz := congrArg ((fderiv ℝ φ y).toLinearMap.comp D) (e.sum_repr' a)
    simp only [map_sum,map_smul,smul_eq_mul,LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe] at hz
    rw [← hz,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  have h2 : (fun y => p y * ⟪A y,a⟫ * φ y) =ᵐ[m] fun y => ∑ j, c j * u j y := by
    filter_upwards [ae_all_iff.mpr he] with y hy
    rw [← e.sum_inner_mul_inner,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by unfold c u; rw [hy]; ring
  simp_rw [h1]
  rw [integral_congr_ae h2,integral_finset_sum _ (fun j _ => (hf j).const_mul _),
    integral_finset_sum _ (fun j _ => (hu j).const_mul _),← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    rw [integral_const_mul,integral_const_mul,← mul_neg]
    exact congrArg (c j * ·) (hw j φ hd hs)

variable [Fintype ι] [DecidableEq ι] [SigmaFinite m]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {X : Coordinates ι Y V}
    {R : ℝ → Rule m (ι × Fin d)} {p : Y → ℝ} {hp : Density m p}
    {q : ℝ → Y → ℝ} {w : ι × Fin d → ℝ × Y → ℝ} {τ T : ℝ}

omit [FiniteDimensional ℝ Y] in
theorem current_score_derivative (hX : CanonicalFrame X)
    (hc : CurrentLimit R hp q τ w T) (hl : LimitPath R hp q T)
    (hd : 0 < τ → ∀ j, ∀ᵐ t ∂volume.restrict (Icc 0 T),
      WeakPartial m (q t) (fun y => w j (t,y)) (axis X e j)) :
    FluxScore X m q (score e q w) τ T := by
  refine ⟨score_measurable e hc hl,fun hτ => ?_⟩
  have hv (j) : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      ∀ᵐ y ∂m, q t y = 0 → w j (t,y) = 0 := Measure.ae_ae_of_ae_prod (hc.vacuum j)
  have hi (j) : ∀ᵐ t ∂volume.restrict (Icc 0 T), Integrable (fun y => w j (t,y)) m :=
    (hc.finite j).prod_right_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc,ae_all_iff.mpr hv,ae_all_iff.mpr hi,
    ae_all_iff.mpr (hd hτ)] with t ht hv' hi' hd'
  intro i a
  let D := (hX.linear i).mk' (X.kick i)
  refine combine_partial e (g := fun j y => w (i,j) (t,y))
    (A := fun y => score e q w t y i) D (hl.path.density t ht).integrable
      (fun j => hi' (i,j)) ?_ (fun j => hd' (i,j)) a
  intro j
  filter_upwards [hv' (i,j)] with y hy
  rw [score_pair]
  by_cases h : q t y = 0
  · simp [h,hy h]
  exact (mul_div_cancel₀ _ h).symm

end
end JabinWang.JFA.Split
