import JabinWang.Theorem1Form
import JabinWang.SolenoidalPerturbation

/-!
# Subtracting external fields and testing a separate current
-/

namespace JabinWang

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

noncomputable section

variable {N d : ℕ} {T σ : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F H : Cell d → E} {f b : Cell d → ℝ}
  {κ : KernelDistribution d} {ρ q : ℝ → (Fin N → Cell d) → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E}

theorem BoundedDivergence.neg (h : BoundedDivergence F f e) :
    BoundedDivergence (-F) (-f) e := by
  refine ⟨h.measurable.neg,fun b x => congrArg Neg.neg (h.periodic b x),
    h.div_measurable.neg,fun b x => congrArg Neg.neg (h.div_periodic b x),h.div_mem.neg,?_⟩
  intro u hu
  obtain ⟨hi,he⟩ := h.divergence u hu
  simp only [Pi.neg_apply,inner_neg_left,neg_mul,Finset.sum_neg_distrib,integral_neg,he]
  exact ⟨hi.neg,trivial⟩

theorem BoundedDivergence.sub (h : BoundedDivergence F f e) (hh : BoundedDivergence H b e) :
    BoundedDivergence (F - H) (f - b) e := by
  simpa only [sub_eq_add_neg] using h.add hh.neg

/-- The background whose current we estimate need not be the field
in the equation. This uses only the Fisher information of the law. -/
theorem ClosedEntropySolution.other_current (e : OrthonormalBasis (Fin d) ℝ E)
    (h : ClosedEntropySolution ρ w e F f κ σ T) (hT : 0 ≤ T)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (hH : BoundedDivergence H b e) (hb : FormMultiplier (fun x => ‖H x‖)) :
    ParticleCurrent ρ H T := by
  obtain ⟨C,hC⟩ := hb
  have hs := h.fisher_gradient e.orthonormal h0 (right_mem_Icc.mpr hT)
  intro i
  have hi := (hs.form_estimate e h.measurable h.nonneg h.mass hT hC
    hH.measurable.norm.measurable (fun a x => congrArg norm (hH.periodic a x)) i).1
  exact (integrable_norm_iff (hH.measurable.comp_measurable
    ((measurable_pi_apply i).comp measurable_snd)).aestronglyMeasurable).mp hi

theorem EndpointSolution.other_current (e : OrthonormalBasis (Fin d) ℝ E)
    (h : EndpointSolution ρ q w e F f κ σ T) (hT : 0 ≤ T)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (hH : BoundedDivergence H b e) (hb : FormMultiplier (fun x => ‖H x‖)) :
    ParticleCurrent ρ H T :=
  (h.version.current_iff le_rfl).mpr
    (h.solution.other_current e hT (h.version.initial_absolute.symm.trans_ne h0) hH hb)

end

end JabinWang
