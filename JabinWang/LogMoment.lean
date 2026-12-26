import JabinWang.Entropy
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen

/-!
# Logarithmic moments of bounded observables

Averaging the exponential in one coordinate preserves the full
exponential integral. These facts will be used for the entropy
comparison of overlapping particle marginals.
-/

namespace JabinWang
open MeasureTheory Finset Real Function

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {N : ℕ}

structure BoundedObservable (g : X → ℝ) : Prop where
  measurable : Measurable g
  bounded : ∃ C, ∀ x, |g x| ≤ C

noncomputable def logMoment (μ : Measure X) (g : X → ℝ) : ℝ :=
  log (∫ x, exp (g x) ∂μ)

noncomputable def logAverage (μ : Measure X) (i : Fin N) (g : (Fin N → X) → ℝ)
    (x : Fin N → X) : ℝ :=
  logMoment μ (fun y => g (update x i y))

namespace BoundedObservable

variable {g : X → ℝ} {μ : Measure X}

theorem comp (h : BoundedObservable g) {u : Y → X} (hu : Measurable u) :
    BoundedObservable (fun y => g (u y)) := by
  obtain ⟨C, hc⟩ := h.bounded
  exact ⟨h.measurable.comp hu, C, fun _ => hc _⟩

theorem exponential (h : BoundedObservable g) : BoundedObservable (fun x => exp (g x)) := by
  obtain ⟨C, hc⟩ := h.bounded
  exact ⟨h.measurable.exp, exp C, fun x => (abs_of_pos (exp_pos _)).trans_le
    (exp_le_exp.mpr ((le_abs_self _).trans (hc x)))⟩

theorem sub_const (h : BoundedObservable g) (b : ℝ) : BoundedObservable (fun x => g x - b) := by
  obtain ⟨C, hc⟩ := h.bounded
  exact ⟨h.measurable.sub_const b, C + |b|, fun x => (abs_sub _ _).trans
    (add_le_add (hc x) le_rfl)⟩

theorem sum_div {ι : Type*} [Fintype ι] {f : ι → X → ℝ} (hf : ∀ i, BoundedObservable (f i))
    (k : ℝ) : BoundedObservable (fun x => (∑ i, f i x) / k) := by
  choose C hC using fun i => (hf i).bounded
  refine ⟨(Finset.measurable_sum univ fun i _ => (hf i).measurable).div_const k,
    (∑ i, C i) / |k|, fun x => ?_⟩
  rw [abs_div]
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i _ => hC i x)) (abs_nonneg _)

theorem integrable (h : BoundedObservable g) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable g μ := by
  obtain ⟨C, hc⟩ := h.bounded
  exact Integrable.of_bound h.measurable.aestronglyMeasurable C (ae_of_all _ hc)

theorem weighted (h : BoundedObservable g) {p : X → ℝ} (hp : Integrable p μ) :
    Integrable (fun x => p x * g x) μ := by
  obtain ⟨C, hc⟩ := h.bounded
  exact hp.mul_of_top_left (memLp_top_of_bound h.measurable.aestronglyMeasurable C
    (ae_of_all _ hc))

variable [IsProbabilityMeasure μ]

theorem exp_logMoment (h : BoundedObservable g) (μ : Measure X) [IsProbabilityMeasure μ] :
    exp (logMoment μ g) = ∫ x, exp (g x) ∂μ :=
  exp_log (integral_exp_pos (h.exponential.integrable μ))

theorem logMoment_bound (h : BoundedObservable g) {C : ℝ} (hc : ∀ x, |g x| ≤ C) :
    |logMoment μ g| ≤ C := by
  have hi := h.exponential.integrable μ
  rw [abs_le, ← exp_le_exp, ← exp_le_exp (x := logMoment μ g), h.exp_logMoment μ]
  constructor
  · simpa using integral_mono (integrable_const (exp (-C))) hi
      (fun x => exp_le_exp.mpr (abs_le.mp (hc x)).1)
  · simpa using integral_mono hi (integrable_const (exp C))
      (fun x => exp_le_exp.mpr (abs_le.mp (hc x)).2)

variable {f : (Fin N → X) → ℝ}

theorem average (h : BoundedObservable f) (μ : Measure X) [IsProbabilityMeasure μ] (i : Fin N) :
    BoundedObservable (logAverage μ i f) := by
  obtain ⟨C, hc⟩ := h.bounded
  refine ⟨(h.measurable.exp.comp measurable_update').stronglyMeasurable.integral_prod_right'.measurable.log,
    C, fun x => ?_⟩
  exact (h.comp (measurable_update x (a := i))).logMoment_bound (fun _ => hc _)

end BoundedObservable

/-- Compare product integrals by integrating just one coordinate at
a time. There is no need for a conditional density. -/
theorem integral_le_of_update (μ : Measure X) [IsProbabilityMeasure μ]
    {f g : (Fin N → X) → ℝ} (i : Fin N)
    (hf : Integrable f (Measure.pi fun _ => μ)) (hg : Integrable g (Measure.pi fun _ => μ))
    (h : ∀ x : Fin N → X, (∫ y, f (update x i y) ∂μ) ≤ ∫ y, g (update x i y) ∂μ) :
    (∫ x, f x ∂Measure.pi fun _ => μ) ≤ ∫ x, g x ∂Measure.pi fun _ => μ := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨a, _⟩ := (ae_of_all μ (fun _ => trivial)).exists
    have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) i).symm
    have hi := (he.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hf
    have hj := (he.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hg
    rw [← he.integral_comp' f, ← he.integral_comp' g]
    refine (integral_prod_symm _ hi).le.trans (le_trans ?_ (integral_prod_symm _ hj).ge)
    refine integral_mono hi.integral_prod_right hj.integral_prod_right (fun x => ?_)
    simpa only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.update_insertNth] using h (i.insertNth a x)

theorem logAverage_update (μ : Measure X) (i : Fin N) (f : (Fin N → X) → ℝ)
    (x : Fin N → X) (y : X) :
    logAverage μ i f (update x i y) = logAverage μ i f x := by
  simp [logAverage]

theorem logMoment_average (μ : Measure X) [IsProbabilityMeasure μ] (i : Fin N)
    {f : (Fin N → X) → ℝ} (hf : BoundedObservable f) :
    logMoment (Measure.pi fun _ => μ) (logAverage μ i f) =
      logMoment (Measure.pi fun _ => μ) f := by
  have hi := ((hf.average μ i).exponential.integrable (Measure.pi fun _ => μ))
  have hj := hf.exponential.integrable (Measure.pi fun _ => μ)
  have he (x : Fin N → X) : (∫ y, exp (logAverage μ i f (update x i y)) ∂μ) =
      ∫ y, exp (f (update x i y)) ∂μ := by
    simp only [logAverage_update, integral_const, measureReal_univ_eq_one, one_smul]
    exact (hf.comp (measurable_update x (a := i))).exp_logMoment μ
  exact congrArg log (le_antisymm (integral_le_of_update μ i hi hj fun x => (he x).le)
    (integral_le_of_update μ i hj hi fun x => (he x).ge))

end JabinWang
