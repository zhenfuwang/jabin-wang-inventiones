import JabinWang.EntropyExceptionalLaw

/-!
# Exponential integrability characterized by small entropy tests
-/

namespace JabinWang

open MeasureTheory Filter Real Set
open scoped ENNReal Topology

noncomputable section

namespace EntropyTests

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {g p q : X → ℝ}
  {t a b ε : ℝ} {v : ℕ → X → ℝ}

def HasExponentialMoment (μ : Measure X) (g : X → ℝ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ Integrable (fun x => exp (t * g x)) μ

theorem HasExponentialMoment.transfer {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {f : Y → X} (h : HasExponentialMoment μ g) (hf : MeasurePreserving f ν μ) :
    HasExponentialMoment ν (fun y => g (f y)) := by
  obtain ⟨t,ht,hi⟩ := h
  exact ⟨t,ht,hf.integrable_comp_of_integrable hi⟩

variable [IsProbabilityMeasure μ]

theorem integrable_of_exponential (hg : Measurable g) (hn : ∀ x, 0 ≤ g x)
    (ht : 0 < t) (hi : Integrable (fun x => exp (t * g x)) μ)
    (hp : FiniteEntropyDensity μ p) :
    Integrable (fun x => p x * g x) μ := by
  have hm : Integrable (fun x => exp (-(t * g x))) μ := by
    refine Integrable.of_bound (measurable_const.mul hg).neg.exp.aestronglyMeasurable 1
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht.le (hn _)))
  have hv := (hp.integrable_mul hi hm).div_const t
  refine hv.congr (ae_of_all _ fun x => ?_)
  change p x * (t * g x) / t = p x * g x
  field_simp

theorem HasExponentialMoment.integrable (h : HasExponentialMoment μ g)
    (hg : Measurable g) (hn : ∀ x, 0 ≤ g x) (hp : FiniteEntropyDensity μ p) :
    Integrable (fun x => p x * g x) μ := by
  obtain ⟨t,ht,hi⟩ := h
  exact integrable_of_exponential hg hn ht hi hp

theorem expectation_bound (hg : Measurable g) (hn : ∀ x, 0 ≤ g x)
    (ht : 0 < t) (hi : Integrable (fun x => exp (t * g x)) μ)
    (hp : FiniteEntropyDensity μ p) :
    (∫ x, p x * g x ∂μ) ≤ ((absoluteKL μ p).toReal +
      log (∫ x, exp (t * g x) ∂μ)) / t := by
  have he (x) : p x * (t * g x) = t * (p x * g x) := by ring
  have hh : Integrable (fun x => p x * (t * g x)) μ := by
    simp_rw [he]
    exact (integrable_of_exponential hg hn ht hi hp).const_mul _
  have hu := entropy_variational hp.nonneg hp.mass hp.finite hh hi
  simp_rw [he,integral_const_mul] at hu
  rw [le_div_iff₀ ht,mul_comm,(absoluteKL_formula hp.nonneg hp.mass).2]
  exact hu

/-- It suffices to test on densities with entropy at most a prescribed
positive tolerance and with a lower bound arbitrarily close to one. -/
theorem exponential_iff_small (hg : Measurable g) (hn : ∀ x, 0 ≤ g x)
    (hi : Integrable g μ) (ha : 0 < a) (ha' : a ≤ 1) :
    HasExponentialMoment μ g ↔
      ∀ p : X → ℝ, Measurable p → (∀ x, (1+a)⁻¹ ≤ p x) → FiniteEntropyDensity μ p →
        absoluteKL μ p ≤ ENNReal.ofReal (4*a) → Integrable (fun x => p x * g x) μ := by
  refine ⟨fun h _ _ _ hp _ => h.integrable hg hn hp,fun h => Classical.byContradiction fun he => ?_⟩
  obtain ⟨p,hm,hl,hp,hk,hb⟩ := exceptional_density hg hn hi ha ha'
    (fun t ht ht' => he ⟨t,ht,ht'⟩)
  exact hb (h p hm hl hp hk)

theorem exponential_iff (hg : Measurable g) (hn : ∀ x, 0 ≤ g x) (hi : Integrable g μ) :
    HasExponentialMoment μ g ↔
      ∀ p, FiniteEntropyDensity μ p → Integrable (fun x => p x * g x) μ :=
  ⟨fun h _ hp => h.integrable hg hn hp,fun h =>
    (exponential_iff_small hg hn hi one_pos le_rfl).mpr fun p _ _ hp _ => h p hp⟩

end EntropyTests

end

end JabinWang
