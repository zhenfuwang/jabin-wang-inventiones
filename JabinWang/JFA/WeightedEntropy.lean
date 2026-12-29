import JabinWang.JFA.FloorTilt
import JabinWang.JFA.Drifts

/-!
# Entropy relative to a weight on infinite volume

The lower bound for the Boltzmann functional depends on a tail
expectation, even though the reference measure can have infinite mass.
Application to product weights keeps the additive constant linear in
the particle count.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

variable {ι Y Z : Type*} [Fintype ι] [MeasurableSpace Y] [MeasurableSpace Z]
  {m : Measure Y} {μ : Measure Z} {p q F : Y → ℝ} {W : Z → ℝ} {x : Y → ι → Z}
  {B β : ℝ}

/-- Gibbs inequality with a finite, possibly unnormalized, reference
weight relative to a general base measure. -/
theorem weighted_entropy (hp : Density m p)
    (he : Integrable (fun y => Real.log (p y)) (lawOfDensity m p))
    (hi : Integrable F (lawOfDensity m p))
    (hf : Integrable (fun y => Real.exp (F y)) m)
    (hb : (∫ y, Real.exp (F y) ∂m) ≤ Real.exp B) :
    (∫ y, F y ∂lawOfDensity m p) ≤ logMean m p p + B := by
  rw [hp.weighted] at he hi
  have hl := hp.integrable.mul_const (Real.log (Real.exp B) - 1)
  have hu := integral_mono hi ((he.add hl).add (hf.div_const (Real.exp B)))
    (fun y => mul_le_entropy_exp (hp.nonneg y) (F y) (Real.exp_pos B))
  rw [integral_add' (he.add hl) (hf.div_const _),integral_add' he hl,
    integral_mul_const, integral_div,hp.mass,Real.log_exp] at hu
  rw [logMean, hp.integral,hp.integral]
  linarith only [hu,(div_le_one (Real.exp_pos B)).mpr hb]

theorem Sites.exp_sum (hx : Sites m μ x) {f : Z → ℝ}
    (hf : Integrable (fun z => Real.exp (f z)) μ)
    (hb : (∫ z, Real.exp (f z) ∂μ) ≤ Real.exp B) :
    Integrable (fun y => Real.exp (siteSum x f y)) m ∧
      (∫ y, Real.exp (siteSum x f y) ∂m) ≤ Real.exp (Fintype.card ι * B) := by
  have he : (fun y => Real.exp (siteSum x f y)) = siteProd x (fun z => Real.exp (f z)) := by
    funext y
    rw [siteSum,Real.exp_sum]
    rfl
  obtain ⟨hi,hv⟩ := hx.product _ hf
  rw [he]
  exact ⟨hi,hv.le.trans ((pow_le_pow_left₀
    (integral_nonneg fun _ => (Real.exp_pos _).le) hb _).trans_eq (Real.exp_nat_mul _ _).symm)⟩

theorem TailWeight.entropy (h : TailWeight μ W β) (hx : Sites m μ x) (hp : Density m p)
    (he : Integrable (fun y => Real.log (p y)) (lawOfDensity m p))
    (hi : Integrable (siteSum x W) (lawOfDensity m p)) :
    -(∫ y, siteSum x W y ∂lawOfDensity m p) ≤ logMean m p p + Fintype.card ι * β := by
  have hv := hx.exp_sum (f := fun z => -W z) h.integrable
    (h.mass.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp β)))
  have hu : siteSum x (fun z => -W z) = fun y => -siteSum x W y := by
    funext y
    simp [siteSum]
  rw [hu] at hv
  rw [← integral_neg]
  exact weighted_entropy hp he hi.neg hv.1 hv.2

/-- An exponential moment controls an observable under a law of finite
relative entropy. The observable need not be bounded. -/
theorem kl_tilt (hp : Density m p) (hq : Density m q)
    (hk : densityKL m p q ≠ ∞) (hm : Measurable F) (hn : ∀ y, 0 ≤ F y)
    (hf : Integrable (fun y => Real.exp (F y)) (lawOfDensity m q))
    (hb : (∫ y, Real.exp (F y) ∂lawOfDensity m q) ≤ Real.exp B) :
    Integrable F (lawOfDensity m p) ∧
      (∫ y, F y ∂lawOfDensity m p) ≤ (densityKL m p q).toReal + B := by
  have hd := dominated_of_finite hp hq hk
  haveI := hq.probability
  let r y := p y / q y
  have hr : Density (lawOfDensity m q) r :=
    ⟨hp.measurable.div hq.measurable,fun y => div_nonneg (hp.nonneg y) (hq.nonneg y),hd.ratio_mass⟩
  have he : Integrable (fun y => Real.log (r y)) (lawOfDensity (lawOfDensity m q) r) :=
    (hr.weighted _).mpr ((hd.ratio_integrable _).mpr (hd.formula.1.mp hk))
  haveI := hr.probability
  have hi := (density_tilt hr he (integrable_const (0:ℝ)) hm hn hf (fun y => by simp)).1
  have hu := weighted_entropy hr he hi hf hb
  rw [hr.weighted,hd.ratio_integrable,← hp.weighted] at hi
  rw [logMean,hr.integral,hr.integral,hd.ratio_pair,hd.ratio_pair] at hu
  rw [hp.integral,hd.formula.2]
  exact ⟨hi,hu⟩

end
end JabinWang.JFA
