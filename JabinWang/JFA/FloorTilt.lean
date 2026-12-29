import JabinWang.JFA.Sites

/-!
# A preliminary entropy estimate on an infinite volume phase space

The constant floor added to the reference would have infinite mass.
Multiplication by an integrable weight restores the finite exponential
integral. Only this preliminary estimate uses the weight.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

variable {ι Y Z : Type*} [Fintype ι] [MeasurableSpace Y] [MeasurableSpace Z]
  {m : Measure Y} {μ : Measure Z} {x : Y → ι → Z} {p : Y → ℝ} {q W : Z → ℝ}
  {B C δ θ β : ℝ}

/-- A nonnegative function W such that exp(-W) has finite integral. -/
structure TailWeight (μ : Measure Z) (W : Z → ℝ) (β : ℝ) : Prop where
  measurable : Measurable W
  nonneg : ∀ z, 0 ≤ W z
  integrable : Integrable (fun z => Real.exp (-W z)) μ
  mass : ∫ z, Real.exp (-W z) ∂μ ≤ β

theorem TailWeight.mass_nonneg (hW : TailWeight μ W β) : 0 ≤ β :=
  (integral_nonneg fun z => (Real.exp_pos (-W z)).le).trans hW.mass

/-- Young's inequality without a probability assumption on the volume.
The exponential majorant also proves integrability of the observable. -/
theorem density_tilt {g a H : Y → ℝ} (hp : Density m p)
    (hi : Integrable (fun y => Real.log (p y)) (lawOfDensity m p))
    (ha : Integrable a (lawOfDensity m p))
    (hg : Measurable g) (hn : ∀ y, 0 ≤ g y) (hh : Integrable H m)
    (hb : ∀ y, Real.exp (g y + a y) ≤ H y) :
    Integrable g (lawOfDensity m p) ∧
    (∫ y, g y ∂lawOfDensity m p) ≤ logMean m p p - (∫ y, a y ∂lawOfDensity m p) +
      ∫ y, H y ∂m := by
  rw [hp.weighted] at hi ha
  have hc (y : Y) : p y * g y ≤ p y * Real.log (p y) - p y * a y + H y := by
    have h := mul_le_entropy_exp (hp.nonneg y) (g y + a y) one_pos
    rw [Real.log_one, div_one] at h
    linarith only [h,hb y,hp.nonneg y]
  have hd := (hi.sub ha).add hh
  have hj : Integrable (fun y => p y * g y) m := by
    refine hd.mono' (hp.measurable.mul hg).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hp.nonneg y) (hn y))]
    exact hc y
  refine ⟨(hp.weighted _).mpr hj, ?_⟩
  have h := integral_mono hj hd hc
  simp only [Pi.add_apply, Pi.sub_apply] at h
  have he : Integrable (fun y => p y * Real.log (p y) - p y * a y) m := hi.sub ha
  rw [integral_add he hh, integral_sub hi ha] at h
  rw [logMean, hp.integral, hp.integral, hp.integral]
  exact h

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Z → V}

/-- A single majorant works for every floor. -/
def tiltMajorant (q W : Z → ℝ) (S : Z → V) (δ : ℝ) (z : Z) :=
  q z * Real.exp (δ * ‖S z‖) + Real.exp (-W z)

theorem tiltMajorant_bound (hq : Density μ q) (hW : TailWeight μ W β)
    (n : ℕ) (S : Z → V) (δ : ℝ) (z : Z) :
    Real.exp (δ * ‖raisedScore n q S z‖ + (Real.log (raised n q z) - W z)) ≤
      tiltMajorant q W S δ z := by
  rw [Real.exp_add, sub_eq_add_neg, Real.exp_add, Real.exp_log (raised_pos hq _ _),
    ← mul_assoc, mul_comm _ (raised n q z)]
  refine (mul_le_mul_of_nonneg_right (raised_exponential hq n S δ z)
    (Real.exp_pos _).le).trans ?_
  rw [add_mul]
  exact add_le_add
    (mul_le_of_le_one_right (mul_nonneg (hq.nonneg z) (Real.exp_pos _).le)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hW.nonneg z))))
    (mul_le_of_le_one_left (Real.exp_pos _).le (level_le_one _))

omit [MeasurableSpace Y] in
theorem product_tiltMajorant (x : Y → ι → Z) (hq : Density μ q)
    (hW : TailWeight μ W β) (n : ℕ) (S : Z → V) (δ : ℝ) (y : Y) :
    Real.exp (δ * siteSum x (fun z => ‖raisedScore n q S z‖) y +
      (Real.log (siteProd x (raised n q) y) - siteSum x W y)) ≤
      siteProd x (tiltMajorant q W S δ) y := by
  rw [log_siteProd (raised_pos hq n)]
  unfold siteSum
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Real.exp_sum]
  exact Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le)
    (fun _ _ => tiltMajorant_bound hq hW n S δ _)

omit [NormedSpace ℝ V] in
theorem tiltMajorant_integral (hx : Sites m μ x) (hq : Density μ q)
    (hW : TailWeight μ W β)
    (he : ExponentialBound (lawOfDensity μ q) (fun z => ‖S z‖) δ θ) :
    Integrable (siteProd x (tiltMajorant q W S δ)) m ∧
    (∫ y, siteProd x (tiltMajorant q W S δ) y ∂m) ≤ (θ + β) ^ Fintype.card ι := by
  have hi := (hq.weighted _).mp he.integrable
  have hh : Integrable (tiltMajorant q W S δ) μ := hi.add hW.integrable
  obtain ⟨hp,hu⟩ := hx.product _ hh
  refine ⟨hp,hu.le.trans (pow_le_pow_left₀ (integral_nonneg fun z =>
    add_nonneg (mul_nonneg (hq.nonneg z) (Real.exp_pos _).le) (Real.exp_pos _).le) ?_ _)⟩
  rw [integral_add hi hW.integrable, ← hq.integral (fun z => Real.exp (δ * ‖S z‖))]
  exact add_le_add he.bound hW.mass

theorem raised_sum_measurable (hx : Sites m μ x) (hq : Density μ q) (n : ℕ)
    (hS : Measurable (fun z => ‖S z‖)) :
    Measurable (siteSum x (fun z => ‖raisedScore n q S z‖)) := by
  refine Finset.measurable_sum (f := fun i y => ‖raisedScore n q S (x y i)‖)
    Finset.univ fun i _ => ?_
  simp only [raisedScore,norm_smul]
  exact ((hq.measurable.div (hq.measurable.add_const _)).norm.mul hS).comp (hx.measurable i)

/-- In the first comparison the constant is allowed to grow with the
number of sites. The dependence on the floor is uniform. -/
theorem raised_score_estimate (hx : Sites m μ x) (hp : Density m p)
    (hi : Integrable (fun y => Real.log (p y)) (lawOfDensity m p))
    (hq : Density μ q) (hb : ∀ z, q z ≤ B)
    (he : ExponentialBound (lawOfDensity μ q) (fun z => ‖S z‖) δ θ)
    (hW : TailWeight μ W β) (hw : Integrable (siteSum x W) (lawOfDensity m p))
    (hc : (∫ y, siteSum x W y ∂lawOfDensity m p) ≤ C) (n : ℕ) :
    let g := siteSum x (fun z => ‖raisedScore n q S z‖)
    Integrable g (lawOfDensity m p) ∧
    δ * (∫ y, g y ∂lawOfDensity m p) ≤
      logMean m p p - logMean m p (siteProd x (raised n q)) + (C + (θ + β) ^ Fintype.card ι) := by
  haveI := hp.probability
  have hj := (hx.floors hq hb).logs (P := lawOfDensity m p) n
  obtain ⟨hu,hl⟩ := tiltMajorant_integral hx hq hW he
  obtain ⟨hg,hg'⟩ := density_tilt hp hi (hj.sub hw)
    ((raised_sum_measurable hx hq n he.measurable).const_mul δ)
    (fun _ => mul_nonneg he.positive.le (Finset.sum_nonneg fun _ _ => norm_nonneg _)) hu
    (product_tiltMajorant x hq hW n S δ)
  simp only [Pi.sub_apply, integral_const_mul] at hg'
  rw [integral_sub hj hw] at hg'
  refine ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr he.positive.ne') _).mp hg,?_⟩
  dsimp only [logMean]
  unfold logMean at hg'
  linarith only [hg', hl, hc]

end
end JabinWang.JFA
