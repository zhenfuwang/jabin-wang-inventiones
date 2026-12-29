import JabinWang.JFA.FloorTilt

/-!
# Control and convergence of the regularized force terms
-/

namespace JabinWang.JFA

open MeasureTheory Filter
open scoped RealInnerProductSpace Topology
noncomputable section

variable {ι Y Z : Type*} [Fintype ι] [MeasurableSpace Y] [MeasurableSpace Z]
  {m : Measure Y} {μ : Measure Z} {x : Y → ι → Z} {p : Y → ℝ} {q W : Z → ℝ}
  {B C δ θ β M : ℝ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {A : Y → ι → V} {S : Z → V}

/-- The local force discrepancy paired with the score at every site. -/
def work (x : Y → ι → Z) (A : Y → ι → V) (S : Z → V) (y : Y) :=
  ∑ i, ⟪S (x y i), A y i⟫

omit [MeasurableSpace Y] [MeasurableSpace Z] in
theorem work_le (ha : ∀ y i, ‖A y i‖ ≤ M) (x : Y → ι → Z) (S : Z → V) (y : Y) :
    ‖work x A S y‖ ≤ M * siteSum x (fun z => ‖S z‖) y := by
  rw [work, siteSum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Real.norm_eq_abs, mul_comm]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (ha y i) (norm_nonneg _))

variable [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]

theorem work_measurable (hx : Sites m μ x) (ha : ∀ i, Measurable fun y => A y i)
    (hS : Measurable S) : Measurable (work x A S) :=
  Finset.measurable_sum (f := fun i y => ⟪S (x y i), A y i⟫) Finset.univ
    fun i _ => continuous_inner.measurable.comp
      ((hS.comp (hx.measurable i)).prodMk (ha i))

omit [SecondCountableTopology V] in
theorem raisedScore_measurable (hq : Density μ q) (n : ℕ) (hS : Measurable S) :
    Measurable (raisedScore n q S) :=
  (hq.measurable.div (hq.measurable.add_const _)).smul hS

variable (hx : Sites m μ x) (hq : Density μ q) (hb : ∀ z, q z ≤ B)
  (hs : Measurable S) (he : ExponentialBound (lawOfDensity μ q) (fun z => ‖S z‖) δ θ)
  (hW : TailWeight μ W β) (hw : Integrable (siteSum x W) (lawOfDensity m p))
  (hc : (∫ y, siteSum x W y ∂lawOfDensity m p) ≤ C)
  (hM : 0 ≤ M) (ha : ∀ y i, ‖A y i‖ ≤ M) (hma : ∀ i, Measurable fun y => A y i)

include hx hq hb he hW hw hc hs ha hma

include hM in
theorem work_coarse (hp : Density m p)
    (hi : Integrable (fun y => Real.log (p y)) (lawOfDensity m p)) (n : ℕ) :
    Integrable (work x A (raisedScore n q S)) (lawOfDensity m p) ∧
    ‖∫ y, work x A (raisedScore n q S) y ∂lawOfDensity m p‖ ≤
      M / δ * (logMean m p p - logMean m p (siteProd x (raised n q)) +
        (C + (θ + β) ^ Fintype.card ι)) := by
  obtain ⟨hg,hg'⟩ := raised_score_estimate hx hp hi hq hb he hW hw hc n
  have hm := work_measurable hx hma (raisedScore_measurable hq n hs)
  have hi' := (hg.const_mul M).mono' hm.aestronglyMeasurable
    (ae_of_all _ (work_le ha x _))
  refine ⟨hi', (norm_integral_le_integral_norm _).trans ?_⟩
  refine (integral_mono hi'.norm (hg.const_mul M) (work_le ha x _)).trans ?_
  rw [integral_const_mul, div_mul_eq_mul_div, le_div_iff₀ he.positive, mul_assoc, mul_comm _ δ]
  exact mul_le_mul_of_nonneg_left hg' hM

omit hs ha hma [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] in
theorem score_integrable (hp : LogPair m p (siteProd x q)) :
    Integrable (siteSum x (fun z => ‖S z‖)) (lawOfDensity m p) := by
  have ha := site_positive hq.nonneg hp.positive
  have hd n := raised_score_estimate hx hp.left hp.self hq hb he hW hw hc n
  have hle n := (hx.floors hq hb).mean_le hp n
  refine (fatou_bound (F := fun n => siteSum x (fun z => ‖raisedScore n q S z‖))
    (B := (logMean m p p - logMean m p (siteProd x q) +
      (C + (θ + β) ^ Fintype.card ι)) / δ)
    (fun n => (hd n).1) (fun _ => ae_of_all _ fun _ =>
      Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (Finset.measurable_sum (f := fun i y => ‖S (x y i)‖) Finset.univ
      (fun i _ => he.measurable.comp (hx.measurable i))) ?_ ?_).1
  · filter_upwards [ha] with y hy
    exact tendsto_finset_sum _ fun i _ => (raisedScore_limit S (hy i)).norm
  · intro n
    rw [le_div_iff₀ he.positive,mul_comm]
    exact (hd n).2.trans (add_le_add_right (sub_le_sub_left (hle n) _) _)

include hM in
theorem work_converges (hp : LogPair m p (siteProd x q)) :
    Tendsto (fun n => ∫ y, work x A (raisedScore n q S) y ∂lawOfDensity m p)
      atTop (𝓝 (∫ y, work x A S y ∂lawOfDensity m p)) := by
  have hi := score_integrable hx hq hb he hW hw hc hp
  refine tendsto_integral_of_dominated_convergence
    (fun y => M * siteSum x (fun z => ‖S z‖) y)
    (fun n => (work_measurable hx hma
      (raisedScore_measurable hq n hs)).aestronglyMeasurable) (hi.const_mul _) ?_ ?_
  · intro n
    exact ae_of_all _ fun y => (work_le ha x _ y).trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun _ _ => raisedScore_le hq n S _) hM)
  · filter_upwards [site_positive hq.nonneg hp.positive] with y hy
    exact tendsto_finset_sum _ fun i _ =>
      (raisedScore_limit S (hy i)).inner tendsto_const_nhds

end
end JabinWang.JFA
