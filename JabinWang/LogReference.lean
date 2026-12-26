import JabinWang.ReferenceMoments
import JabinWang.WeakLogChain

/-!
# From the reference density to the logarithmic test

The weak chain rule applies before lifting the logarithm to configuration
space. The quotient rule differentiates each spatial component once more
and produces the quadratic gradient term of the Hessian.
-/

namespace JabinWang
open MeasureTheory

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {r : ℝ → Cell d → ℝ} {P : ℝ → InteractionFields (Cell d) d}
  {R : ReferenceEquation (Cell d) E} {e : Fin d → E}

/-- All the weak derivatives of the logarithm and their exponential
moments follow from the hypotheses on the original reference density. -/
theorem TorusReferenceMoments.log (h : TorusReferenceMoments r P R) (he : Orthonormal ℝ e) :
    TorusLogMoments r P e R := by
  obtain ⟨c, hc, hlo⟩ := h.positive
  obtain ⟨C, hhi⟩ := h.bounded
  obtain ⟨B, hB⟩ := h.gradient
  have hd := h.derivatives
  refine h.toLog he ⟨hd.continuous.log (fun z => (hc.trans_le (hlo z)).ne'), ?_,
    (h.log_time e).locallyIntegrable, ?_, fun k => (h.log_hessian he k).locallyIntegrable,
    hd.time.log hd.continuous hd.time_integrable hc hlo hhi,
    fun j => (hd.grad j).log hd.continuous (hd.grad_integrable j) hc hlo hhi, ?_⟩
  · intro a z
    exact congrArg Real.log (hd.periodic a z)
  · intro j
    obtain ⟨M, hM⟩ := h.log_gradient
    have hi : LocallyIntegrable (fun _ : ℝ × Cell d => M) (cellTimeVolume d) :=
      continuous_const.locallyIntegrable
    exact hi.mono (h.measurable_log_gradient j).aestronglyMeasurable
      (ae_of_all _ fun z => (hM j z).trans (Real.le_norm_self _))
  · intro k
    let j := finProdFinEquiv.symm k
    rw [show (ParticleTest.logData r P e R).hessian k = _ from
      funext (logHessian_eq_components (r := r) (P := P) (R := R) he k)]
    exact (hd.hess k).div (hd.grad j.2) hd.continuous (hd.grad_integrable j.2)
      (hd.grad_integrable j.1) (hd.hess_integrable k) hc hlo (hB j.2)

end JabinWang
