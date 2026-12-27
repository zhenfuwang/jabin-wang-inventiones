import JabinWang.EntropyTilt
import JabinWang.PeriodicLpGrowth

/-!
# Linear moment growth gives integrability under finite entropy changes of law
-/

namespace JabinWang
open MeasureTheory InformationTheory Finset Filter
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {N : ℕ}
  {p g : X → ℝ} {K : X → X → ℝ} {B : ℝ}

omit [IsProbabilityMeasure μ] in
theorem LpGrowth.congr_ae {u : X → ℝ} (hl : LpGrowth μ g B) (he : g =ᵐ[μ] u) :
    LpGrowth μ u B := by
  intro n hn
  obtain ⟨hi,hb⟩ := hl n hn
  exact ⟨hi.ae_eq he,by rw [← eLpNorm_congr_ae he]; exact hb⟩

theorem LpGrowth.small_exp (hl : LpGrowth μ g B) (hg : ∀ x, 0 ≤ g x) (hB : 0 ≤ B) :
    ∃ t : ℝ, 0 < t ∧ Integrable (fun x => Real.exp (t * g x)) μ := by
  have hm := (hl 1 le_rfl).1.aestronglyMeasurable.aemeasurable
  let u := fun x => |hm.mk g x|
  have he : g =ᵐ[μ] u := by
    filter_upwards [hm.ae_eq_mk] with x hx
    exact (abs_of_nonneg (hg x)).symm.trans (congrArg abs hx)
  have hu : Measurable u := continuous_abs.measurable.comp hm.measurable_mk
  let t := (Real.exp 1 * B + 1)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have hs : t * (Real.exp 1 * B) < 1 := by
    rw [show t = (Real.exp 1 * B + 1)⁻¹ by rfl,← div_eq_inv_mul,div_lt_one (by positivity)]
    linarith
  refine ⟨t,ht,?_⟩
  have hi := ((hl.congr_ae he).integrable_exp_le hu (fun x => abs_nonneg _) hB ht.le hs).1
  exact hi.congr (he.symm.mono fun _ hx => congrArg (fun y => Real.exp (t * y)) hx)

theorem LpGrowth.integrable_of_finiteKL (hl : LpGrowth μ g B) (hg : ∀ x, 0 ≤ g x)
    (hB : 0 ≤ B) (hD : klDiv ν μ ≠ ∞) : Integrable g ν := by
  obtain ⟨p,hm,hp,hf,he,_⟩ := finiteKL_density hD
  obtain ⟨t,ht,hi⟩ := hl.small_exp hg hB
  have hn : Integrable (fun x => Real.exp (-(t * g x))) μ := by
    have hmG := (hl 1 le_rfl).1.aestronglyMeasurable.aemeasurable
    refine hi.mono' ((hmG.const_mul t).neg.exp.aestronglyMeasurable) ?_
    · filter_upwards with x
      rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
      exact neg_le_self (mul_nonneg ht.le (hg x))
  have hf' := hf.integrable_mul (Φ := fun x => t * g x) hi hn
  have hg' : Integrable (fun x => t * g x) ν := by
    rw [← he,lawOfDensity,integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simpa only [ENNReal.toReal_ofReal (hp _),smul_eq_mul] using hf'
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr ht.ne') _).mp hg'

end JabinWang
