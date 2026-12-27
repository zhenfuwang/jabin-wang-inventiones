import JabinWang.PowerCurrent
import JabinWang.PotentialCurrent
import JabinWang.AllReferences

/-!
# From Definition 2 to traces of (6) and (8)

The current condition is a criterion for the full weak equation up
to the last time. The entropy estimates have no such condition.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure EndpointSolution (ρ q : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (F : Cell d → E) (f : Cell d → ℝ) (κ : KernelDistribution d) (σN t : ℝ) : Prop where
  version : ParticleVersion ρ q t
  solution : ClosedEntropySolution q w e F f κ σN t
  traces : ∃ B, ClosedTraces ρ q (fun _ _ => 1) t (fun _ => B)
  before : ∀ s ∈ Ico 0 t, ParticleEquationAt ρ q e F κ σN s
  terminal : ParticleEquationAt ρ q e F κ σN t ↔ ParticleCurrent ρ F t
  limit : ParticleCurrent ρ F t → JointLimit ρ q t
  power : MemLp F ((d + 1 : ℕ) : ℝ≥0∞) (torusVolume d) → ParticleCurrent ρ F t
  potential : AbsolutePotential (fun x => ‖F x‖) → ParticleCurrent ρ F t

variable {ρ q : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {t σN : ℝ}

/-- The terminal pairing determines the endpoint law independently
of the choice of density and the construction of a trace. -/
theorem ParticleEquationAt.unique {p : ℝ → (Fin N → Cell d) → ℝ}
    (h : ParticleEquationAt ρ q e F κ σN t) (h' : ParticleEquationAt ρ p e F κ σN t)
    (hq : Measurable (q t) ∧ (∀ x, 0 ≤ q t x) ∧ (∫ x, q t x ∂Measure.pi fun _ => torusVolume d) = 1)
    (hp : Measurable (p t) ∧ (∀ x, 0 ≤ p t x) ∧ (∫ x, p t x ∂Measure.pi fun _ => torusVolume d) = 1) :
    q t =ᵐ[Measure.pi (fun _ => torusVolume d)] p t := by
  refine eq_of_joint_tests hq hp fun φ hφ => ?_
  let ψ := fun z : ℝ × (Fin N → Cell d) => φ z.2
  have hψ : MovingConfiguration ψ := ⟨hφ.1.comp contDiff_snd, fun _ => hφ.2.1⟩
  exact (h ψ hψ).2.2.symm.trans (h' ψ hψ).2.2

theorem EndpointSolution.closed (h : EndpointSolution ρ q w e F f κ σN t)
    (hi : ParticleCurrent ρ F t) :
    JointLimit ρ q t ∧ ∀ s ∈ Icc 0 t, ParticleEquationAt ρ q e F κ σN s := by
  refine ⟨h.limit hi, fun s hs => ?_⟩
  rcases hs.2.eq_or_lt with he | he
  · exact he.symm ▸ (h.terminal.mpr hi)
  exact h.before s ⟨hs.1, he⟩

theorem EndpointSolution.bounded (h : EndpointSolution ρ q w e F f κ σN t)
    (hi : MemLp F ∞ (torusVolume d)) :
    JointLimit ρ q t ∧ ∀ s ∈ Icc 0 t, ParticleEquationAt ρ q e F κ σN s :=
  h.closed (h.power (hi.mono_exponent le_top))

/-- The input law at time t need not coincide with the chosen endpoint.
All estimates are for the same selection, including those below for
references chosen after the particle solution. -/
theorem theorem1_endpoints (hN : 0 < N) (ht : 0 < t) (hσN : 0 < σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (hsol : EntropySolution ρ e F f κ σN t) :
    ∃ q w, EndpointSolution ρ q w e F f κ σN t ∧
      ∀ {r : ℝ → Cell d → ℝ} {P : Set ℝ} {σ c : ℝ}, 0 < σ → 0 < c →
        TorusReference r t c P → referenceExponent d ∈ P → CompactFluxEquation κ F r e σ t →
        (∃ v, ReferenceVersion r v t c ∧ TorusReference v t c P ∧ SpaceTimeFluxEquation κ F v e σ t) ∧
        ∀ v, ReferenceVersion r v t c → ReferenceEstimates ρ q r v κ f t σ σN c := by
  obtain ⟨q, w, hv, _, hq, ⟨B, htr⟩, hall⟩ :=
    theorem1_all_references hN ht hσN e hk hd hF h0 hsol
  have hq0 := hv.initial_absolute.symm.trans_ne h0
  have hb := hq.testing hσN e.orthonormal hq0 hq.nonneg hq.mass
  have hf := (hq.finiteAt hq0 t (right_mem_Icc.mpr ht.le)).fisher
  refine ⟨q, w, ⟨hv, hq, ⟨B, htr⟩, fun _ => hq.equation_before ht hσN e hk hd hF.measurable
    h0 hv htr, hq.equation_iff_current ht hσN e hk hd hF.measurable h0 hv htr
      (right_mem_Icc.mpr ht.le), hq.jointLimit_of_current ht hσN e hk hd hF h0 hv htr,
      ?_, ?_⟩, hall⟩
  · exact fun hi => (hv.current_iff le_rfl).mpr
      (hb.current_of_memLp ht.le e.orthonormal hf hF.measurable hF.periodic hi)
  · exact fun ha => (hv.current_iff le_rfl).mpr (hb.current_of_absolute e ht.le hf hF ha)

end JabinWang
