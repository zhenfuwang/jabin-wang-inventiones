import JabinWang.ShearTransverseNecessity
import JabinWang.BackgroundField

/-!
# The terminal equation and Theorem 1 under bounded transverse motion
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Concentration EnergyTest
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear

open Green

variable {m N : ℕ} {T σ θ s t A B C D : ℝ} {g u : Cell m → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {F H : Cell (m+1) → E} {f : Cell (m+1) → ℝ}
  {κ τ : KernelDistribution (m+1)} {K : Fin m → Cell (m+1) → ℝ}
  {p : State N m → ℝ} {ρ : ℝ → State N m → ℝ} {w : Fin N → Slab N m → E}
  {η : ℝ → ℝ} {μ : Measure (Slab N m)}

variable {b : Cell (m+1) → ℝ}

/-- The two distributional divergence hypotheses already imply
integrability of the shear speed. -/
theorem speed_of_perturbation (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hF : BoundedDivergence (field e g + H) f e) (hh : BoundedDivergence H b e) :
    Speed g := by
  have h := hF.sub hh
  rw [add_sub_cancel_right] at h
  exact speed_of_divergence e h

/-- Start with an entropy solution as in Definition 2. A form bound
is used for the background only. The closed particle identity and all
reference comparisons use the same representative. -/
theorem theorem1_transverse (hN : 0 < N) (ht : 0 < T) (hσ : 0 < σ)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hK : TransverseKernel κ K B)
    (hF : BoundedDivergence (field e g + H) f e) (hh : BoundedDivergence H b e)
    (hH : TransverseField H e A) (hb : FormMultiplier (fun x => ‖H x‖))
    (h0 : absoluteKL (base N m) (ρ 0) ≠ ⊤)
    (hsol : EntropySolution ρ e (field e g + H) f κ σ T) :
    let F := field e g + H
    ∃ q w, EndpointSolution ρ q w e F f κ σ T ∧ ParticleCurrent ρ F T ∧
      JointLimit ρ q T ∧ (∀ s ∈ Icc 0 T, ParticleEquationAt ρ q e F κ σ s) ∧
      ∀ {r : ℝ → Cell (m+1) → ℝ} {P : Set ℝ} {ν c : ℝ}, 0 < ν → 0 < c →
        TorusReference r T c P → referenceExponent (m+1) ∈ P → CompactFluxEquation κ F r e ν T →
        (∃ v, ReferenceVersion r v T c ∧ TorusReference v T c P ∧ SpaceTimeFluxEquation κ F v e ν T) ∧
        ∀ v, ReferenceVersion r v T c → ReferenceEstimates ρ q r v κ f T ν σ c := by
  obtain ⟨q,w,he,ha⟩ := theorem1_endpoints hN ht hσ e hk hd hF h0 hsol
  have hg := speed_of_perturbation e hF hh
  have hc := he.other_current e ht.le h0 hh hb
  obtain ⟨_,h⟩ := hsol
  have hi := transverse_current ht hσ e hH hK hg.measurable hg.integrable hh.measurable hc
    h.toProbabilityData h.equation
  exact ⟨q,w,he,hi,(he.closed hi).1,(he.closed hi).2,ha⟩

theorem entropy_necessary (hN : 0 < N) (ht : 0 < T) (hσ : 0 < σ)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hK : TransverseKernel κ K B)
    (hF : BoundedDivergence (field e g + H) f e) (hh : BoundedDivergence H b e)
    (hH : TransverseField H e A) (hb : FormMultiplier (fun x => ‖H x‖))
    (hp : FiniteEntropyDensity (base N m) p)
    (hsol : EntropySolution ρ e (field e g + H) f κ σ T) (h₀ : ρ 0 =ᵐ[base N m] p) :
    Admissible p g 1 1 := by
  have h0 : absoluteKL (base N m) (ρ 0) ≠ ⊤ := (densityKL_congr h₀ (ae_eq_refl _)).trans_ne
    ((absoluteKL_formula hp.nonneg hp.mass).1.mpr hp.finite)
  obtain ⟨q,w,he,_⟩ := theorem1_endpoints hN ht hσ e hk hd hF h0 hsol
  have hc := he.other_current e ht.le h0 hh hb
  have hg := speed_of_perturbation e hF hh
  obtain ⟨_,h⟩ := hsol
  exact transverse_necessary hσ ht e hH hK hg.measurable hg.integrable hh.measurable hc hp
    h.toProbabilityData h.equation h₀

end Shear

end

end JabinWang
