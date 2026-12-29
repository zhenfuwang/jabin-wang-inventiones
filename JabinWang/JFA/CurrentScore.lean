import JabinWang.JFA.GlobalCurrent

/-!
# Recovering the velocity score from scalar currents

The score is defined to be zero on vacuum. Parseval's identity turns
the scalar action into the Fisher integral with its original diffusion
coefficient. The identification of the current as a distributional
derivative is independent of this calculation.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open JabinWang.Existence
open scoped Topology ENNReal RealInnerProductSpace
variable {Y ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {d : ℕ}
  {q : ℝ → Y → ℝ} {w : ι × Fin d → ℝ × Y → ℝ} (e : OrthonormalBasis (Fin d) ℝ V)

def score (e : OrthonormalBasis (Fin d) ℝ V) (q : ℝ → Y → ℝ)
    (w : ι × Fin d → ℝ × Y → ℝ) (t : ℝ) (y : Y) (i : ι) :=
  ∑ j, (w (i,j) (t,y) / q t y) • e j

theorem score_pair (t : ℝ) (y : Y) (i : ι) (j : Fin d) :
    ⟪score e q w t y i,e j⟫ = w (i,j) (t,y) / q t y := by
  simp [score,sum_inner,real_inner_smul_left,orthonormal_iff_ite.mp e.orthonormal]

theorem score_norm (t : ℝ) (y : Y) (i : ι) :
    q t y * ‖score e q w t y i‖ ^ 2 =
      ∑ j, action (q t y) (w (i,j) (t,y)) := by
  rw [← real_inner_self_eq_norm_sq,← e.sum_inner_mul_inner,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_comm _ (e j),score_pair,action]
  by_cases h : q t y = 0
  · simp [h]
  field_simp

variable [Fintype ι] [DecidableEq ι] [MeasurableSpace Y] {m : Measure Y}
  {R : ℝ → Rule m (ι × Fin d)} {p : Y → ℝ} {hp : Density m p} {τ T : ℝ}
  {G : Weighting m} {L : ℝ}

omit [DecidableEq ι] [MeasurableSpace Y] in
theorem score_cost (τ t : ℝ) (y : Y) :
    q t y * fisher τ (score e q w) t y =
      τ * cost (Function.uncurry q) w (t,y) := by
  rw [fisher,dissipation,cost,Fintype.sum_prod_type,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (mul_left_comm _ _ _).trans (congrArg (τ * ·) (score_norm e t y i))

variable (hc : CurrentLimit R hp q τ w T) (hl : LimitPath R hp q T)

include hc hl in
theorem score_measurable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] (i : ι) :
    Measurable (fun z : ℝ × Y => score e q w z.1 z.2 i) :=
  Finset.measurable_sum _ fun j _ =>
    ((hc.measurable (i,j)).div hl.path.measurable).smul measurable_const

variable [SigmaFinite m]
include hc hl in
theorem score_integrable :
    Integrable (Function.uncurry (fisher τ (score e q w))) (flow m q T) := by
  rw [flow,density_integrable hl.path.measurable hl.path.nonneg]
  exact (hc.integrable.const_mul τ).congr (ae_of_all _ fun z => (score_cost e τ z.1 z.2).symm)

include hc hl

theorem score_accumulated (hT : 0 ≤ T) :
    accumulated (laws m q) (fisher τ (score e q w)) T =
      τ * ∫ z, cost (Function.uncurry q) w z ∂cylinder m T := by
  have he := hl.path.integral (score_integrable e hc hl) hT
  rw [← show (∫ z, Function.uncurry (fisher τ (score e q w)) z ∂flow m q T) =
    accumulated (laws m q) (fisher τ (score e q w)) T from he]
  rw [flow,density_integral hl.path.measurable hl.path.nonneg,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun z => score_cost e τ z.1 z.2)

theorem score_dissipates (s : SliceControl G R hp L T) (hτ : 0 ≤ τ) (hT : 0 ≤ T) :
    DissipatesAt m q (score e q w) τ T := by
  have hs := (hl.lower s (right_mem_Icc.mpr hT)).1
  refine ⟨hs.toDensity,(hs.weighted _).mpr hs.finite,?_⟩
  rw [score_accumulated e hc hl hT,logMean,hs.integral,logMean,hl.initial,hp.integral]
  exact hc.entropy s hl hτ hT

omit hc hl in
theorem score_entropy_path (s : SliceControl G R hp L T) (hτ : 0 ≤ τ) (hT : 0 ≤ T)
    (h : ∀ t, 0 ≤ t → CurrentLimit R hp q τ w t) (hpq : LimitPath R hp q T) :
    Dissipates m q (score e q w) τ T := by
  refine ⟨hτ,by rw [hpq.initial]; exact hp,?_,
    hpq.path.path (score_integrable e (h T hT) hpq) hT,?_⟩
  · rw [laws,hpq.initial]
    exact (hp.weighted _).mpr s.finite
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact score_dissipates e (h t ht.1) (hpq.restrict ht.2) (s.restrict ht.2) hτ ht.1

end
end JabinWang.JFA.Split
