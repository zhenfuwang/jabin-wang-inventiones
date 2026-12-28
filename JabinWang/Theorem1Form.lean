import JabinWang.FormEstimate
import JabinWang.EndpointSolution

/-!
# Theorem 1 including the terminal equation for form-bounded speeds
-/

namespace JabinWang
open MeasureTheory Set Filter Finset
open scoped ENNReal RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {F : Cell d → E} {f k : Cell d → ℝ} {t C σ T : ℝ}
  {κ : KernelDistribution d}

variable {q : ℝ → (Fin N → Cell d) → ℝ} {σN : ℝ}

theorem ClosedEntropySolution.form_current (e : OrthonormalBasis (Fin d) ℝ E)
    (h : ClosedEntropySolution ρ w e F f κ σN T) (hT : 0 ≤ T)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (hF : BoundedDivergence F f e) (hb : FormMultiplier (fun x => ‖F x‖)) :
    ParticleCurrent ρ F T := by
  obtain ⟨C,hC⟩ := hb
  have hs := h.fisher_gradient e.orthonormal h0 (right_mem_Icc.mpr hT)
  intro i
  have hi := (hs.form_estimate e h.measurable h.nonneg h.mass hT hC
    hF.measurable.norm.measurable (fun b x => congrArg norm (hF.periodic b x)) i).1
  exact (integrable_norm_iff (hF.measurable.comp_measurable
    ((measurable_pi_apply i).comp measurable_snd)).aestronglyMeasurable).mp hi

theorem EndpointSolution.form_current (e : OrthonormalBasis (Fin d) ℝ E)
    (h : EndpointSolution ρ q w e F f κ σN T) (hT : 0 ≤ T)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (hF : BoundedDivergence F f e) (hb : FormMultiplier (fun x => ‖F x‖)) :
    ParticleCurrent ρ F T :=
  (h.version.current_iff le_rfl).mpr
    (h.solution.form_current e hT (h.version.initial_absolute.symm.trans_ne h0) hF hb)

/-- The joint representative, the original weak gradient, the full current
and the terminal equation work simultaneously for every reference. -/
theorem theorem1_form (hN : 0 < N) (ht : 0 < t) (hσN : 0 < σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (hsol : EntropySolution ρ e F f κ σN t)
    (hb : FormMultiplier (fun x => ‖F x‖)) :
    ∃ q w, EndpointSolution ρ q w e F f κ σN t ∧ ParticleCurrent ρ F t ∧
      JointLimit ρ q t ∧ (∀ s ∈ Icc 0 t, ParticleEquationAt ρ q e F κ σN s) ∧
      ∀ {r : ℝ → Cell d → ℝ} {P : Set ℝ} {σ c : ℝ}, 0 < σ → 0 < c →
        TorusReference r t c P → referenceExponent d ∈ P → CompactFluxEquation κ F r e σ t →
        (∃ v, ReferenceVersion r v t c ∧ TorusReference v t c P ∧ SpaceTimeFluxEquation κ F v e σ t) ∧
        ∀ v, ReferenceVersion r v t c → ReferenceEstimates ρ q r v κ f t σ σN c := by
  obtain ⟨q,w,he,ha⟩ := theorem1_endpoints hN ht hσN e hk hd hF h0 hsol
  have hi := he.form_current e ht.le h0 hF hb
  exact ⟨q,w,he,hi,(he.closed hi).1,(he.closed hi).2,ha⟩

/-- Critical weak integrability suffices even when (6) was originally
tested only before the terminal time. -/
theorem theorem1_weak_critical (hN : 0 < N) (ht : 0 < t) (hσN : 0 < σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (hsol : EntropySolution ρ e F f κ σN t) (hdim : 2 < d)
    (hb : WeakTail (torusVolume d) ((d:ℝ)/2) (fun x => ‖F x‖) C) :
    ∃ q w, EndpointSolution ρ q w e F f κ σN t ∧ ParticleCurrent ρ F t ∧
      JointLimit ρ q t ∧ (∀ s ∈ Icc 0 t, ParticleEquationAt ρ q e F κ σN s) ∧
      ∀ {r : ℝ → Cell d → ℝ} {P : Set ℝ} {σ c : ℝ}, 0 < σ → 0 < c →
        TorusReference r t c P → referenceExponent d ∈ P → CompactFluxEquation κ F r e σ t →
        (∃ v, ReferenceVersion r v t c ∧ TorusReference v t c P ∧ SpaceTimeFluxEquation κ F v e σ t) ∧
        ∀ v, ReferenceVersion r v t c → ReferenceEstimates ρ q r v κ f t σ σN c :=
  theorem1_form hN ht hσN e hk hd hF h0 hsol (hb.formMultiplier hdim)

end JabinWang
