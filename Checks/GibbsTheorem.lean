import Checks.GibbsDensity
import Checks.FirstOrder
import JabinWang.Theorem1Functions
import JabinWang.AbsoluteInteraction

/-!
# Theorem 1 for the Gibbs law of an arbitrary smooth even pair potential

The particle diffusivity is one. The uniform reference solves the
mean-field equation for every positive diffusivity, so the example
also allows distinct diffusivities. The last assertion checks the
exact sign and factor in (8) using the ordinary divergence of the force.
-/

namespace JabinWang.Checks
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

variable {N d : ℕ} {W : Cell d → ℝ} {t σ : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem zero_field (e : Fin d → E) : BoundedDivergence (0 : Cell d → E) 0 e := by
  refine ⟨stronglyMeasurable_const, fun _ _ => rfl, measurable_const, fun _ _ => rfl,
    MemLp.zero, fun φ _ => ?_⟩
  simp

theorem PairPotential.theorem1 (h : PairPotential W) (hN : 0 < N) (ht : 0 < t)
    (hσ : 0 < σ) (hle : σ ≤ 1) (e : OrthonormalBasis (Fin d) ℝ E) :
    let K := gibbsKernel W
    let D := classicalDivergence K
    let p := fun _ : ℝ => gibbsDensity (N := N) W
    let w := (configurationTest e (p 0)).grad
    let r := fun (_ : ℝ) (_ : Cell d) => (1 : ℝ)
    FunctionFluxEquation K 0 r e σ t ∧
    FunctionEntropySolution p w e 0 0 K D 1 t ∧
    FunctionEstimate p r w e 0 0 K D t σ 1 1 ∧
    ∀ s ∈ Icc 0 t, particleKL (torusVolume d) (p s) (r s) ≤
        FirstOrder.extendedUpper p r (functionKernel K) 0 t σ 1 1 s ∧
      let μ := particleLaw (Measure.pi fun _ => torusVolume d) p s
      functionDivergence μ D = -scoreEnergy μ (densityScore p w) := by
  intro K D p w r
  obtain ⟨_, hb⟩ := h.balance N
  obtain ⟨hk, hd⟩ := h.membership
  have hK := integrableKernel_of_smooth h.kernel_test
  have ha := (classicalDivergence_test h.kernel_test).absolutePotential
  have hr := uniform_reference d t
  have hF := zero_field e
  have hflux := uniform_torusFlux hk hF σ t
  have heq := (functionFlux_iff_compact hK.density ht.le (hr.data (referenceExponent_mem d)).1).mpr
    (hflux.interior.spaceTime ht le_rfl hr (referenceExponent_mem d) hk hd e.orthonormal hF).compact
  have hw := ((hb.solution e.orthonormal ht.le).weak ht.le).compact ht zero_lt_one e hk hd
    hF.measurable
  have h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (p 0) ≠ ∞ :=
    (absoluteKL_formula (ae_of_all _ fun x => (hb.positive x).le) hb.mass).1.mpr hb.entropy
  have hsol := (functionEntropySolution_iff_compact ht zero_lt_one e hK hk hd hF
    (fun j => (h.kernel_test j).absolutePotential) ha h0).mpr hw
  have hu := theorem1_functions hN ht hσ hle zero_lt_one e hK hk hd hF hr heq hsol
  refine ⟨heq, hsol, hu, fun s hs => ⟨hu.continuous ht continuousOn_const
    (fun _ _ => by dsimp only [p]; exact continuousOn_const) s hs, ?_⟩⟩
  have hp := hw.pairTests_closed e ht zero_lt_one hk hd hF h0 hs
  exact (hp.divergence hd hK.divergence (hp.divergence_integrable hK ha)).symm.trans
    (hb.divergence e.orthonormal hs.1)

end JabinWang.Checks
