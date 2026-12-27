import Checks.VortexComparison
import Checks.TerminalSlice
import JabinWang.InviscidRawTraces
import JabinWang.Theorem2Closed

/-!
# A terminal change for the transposed vortex equation

At zero viscosity the uniform law can be changed to a product density
of normalized entropy two at the last time. The compact weak equation
and the almost everywhere dissipation inequality still hold. The
selected laws recover the uniform density even at that time.
-/

namespace JabinWang.Checks.VortexWave
open MeasureTheory Set Filter Inviscid VortexHeat
open scoped ENNReal

theorem terminal {t : ℝ} (ht : 0 < t) :
    ∃ U : ℝ, 0 < U ∧ ∀ N : ℕ, 0 < N →
      let p := fun (s : ℝ) (x : Fin N → Cell 2) => if s = t then productDensity N strip x else 1
      WeakSolution p 0 shearBasis 0 0 exceptional spike 1 0 t ∧
      (∀ s, (∫ x, p s x ∂jointVolume N 2) = 1) ∧
      particleKL (torusVolume 2) (p t) (fun _ => 1) = 2 ∧
      ∃ q, ClosedFlow p q 0 shearBasis 0 0 exceptional spike 1 0 0 t ∧
        (∀ s ∈ Icc 0 t, q s =ᵐ[jointVolume N 2] fun _ => 1) ∧
        FunctionDissipation q 0 (E := EuclideanSpace ℝ (Fin 2)) 0 spike 0 t ∧
        ClosedEqual q (fun _ => profile) U 1 t := by
  obtain ⟨B,hr⟩ := reference t
  obtain ⟨J,hJ,hlog⟩ := log_lip.slice
  obtain ⟨M,hM,hs⟩ := hessian
  have he := functionFlux_congr (equation ht.le) exceptional_ae
  obtain ⟨v, hv⟩ := theorem2_closed (EuclideanSpace.basisFun (Fin 2) ℝ) (by decide) ht
    le_rfl hJ hM (zero_field _) exceptional_kernel hr he
    (ae_of_all _ fun _ => hlog) (ae_of_all _ fun _ => hs)
  refine ⟨_, hessianCoefficient_pos 2 (Real.exp (-J)) B (B * J) hM, ?_⟩
  intro N hN p
  let a := fun (_ : ℝ) (_ : Fin N → Cell 2) => (1 : ℝ)
  have ha : ParticleVersion a p t := by
    refine ⟨measurable_const, Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      ((measurable_productDensity N strip_measurable).comp measurable_snd) measurable_const,
      by simp [p, a, ht.ne], ?_⟩
    have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by simp [ae_iff]
    filter_upwards [ae_restrict_of_ae hne] with s hs
    simp [a, p, hs]
  have hw := (exceptional_particle N ht).congr ha
  have h0 : absoluteKL (jointVolume N 2) (p 0) ≠ ∞ := by
    simp [absoluteKL, densityKL, p, ht.ne]
  obtain ⟨q, hq, hb⟩ := hv.apply hN le_rfl hw h0
  refine ⟨hw, ?_, ?_, q, hq, ?_, hq.solution.dissipation_all _ (right_mem_Icc.mpr ht.le), ?_⟩
  · intro s
    by_cases h : s = t
    · simpa only [p, if_pos h] using integral_productDensity N strip_mass
    · simp [p, h]
  · rw [show p t = productDensity N strip from by ext; simp [p]]
    exact strip_entropy hN
  · intro s hs
    refine hq.trace hs ?_
    intro φ _
    exact tendsto_const_nhds.congr' (ha.pairing s φ)
  · have hcont : ContinuousOn (Function.uncurry (fun _ : ℝ => profile)) (Icc 0 t ×ˢ univ) :=
      (profile_c1.continuous.comp continuous_snd).continuousOn
    have heq := hv.reference.eq_of_continuous ht hcont hv.reference.agree
    intro s hs
    simpa only [heq hs, heq (left_mem_Icc.mpr ht.le), add_zero] using hb.equal s hs

end JabinWang.Checks.VortexWave
