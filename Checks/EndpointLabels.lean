import Checks.TerminalLabels
import JabinWang.CoordinatePrimitive
import JabinWang.EndpointSolution

/-!
# Distinguishing a density at the terminal time from the trace of (6)

For the inverse square root shear and the line interaction the current
is finite. The selected flow satisfies the endpoint formula. The input
still satisfies Definition 2, but its assigned last law fails that formula.
-/

namespace JabinWang.Checks.TerminalLabels
open MeasureTheory Set
open scoped ENNReal

theorem shear_potential : AbsolutePotential (fun x => ‖shearField singularProfile x‖) := by
  simp only [shearField_norm]
  exact coordinate_absolutePotential singularProfile_integrable.norm 1

theorem endpoint_labels {N : ℕ} {t : ℝ} (ht : 0 < t) (hn : 0 < N) :
    let F := shearField singularProfile
    let p := flow t N
    EntropySolution p shearBasis F 0 lineKernel 1 t ∧
      ParticleCurrent p F t ∧
      (∃ q, JointLimit p q t ∧
        ∀ s ∈ Icc 0 t, ParticleEquationAt p q shearBasis F lineKernel 1 s) ∧
      ¬ ParticleEquationAt p p shearBasis F lineKernel 1 t := by
  intro F p
  let m := Measure.pi (fun _ : Fin N => torusVolume 2)
  have hv := (version ht hn).1
  have hi : absoluteKL m (p 0) ≠ ∞ := by
    rw [← hv.initial_absolute]
    simp [absoluteKL, densityKL]
  have hsol := ((counterexample ht).1 N hn).1
  obtain ⟨q, w, hq, _⟩ := theorem1_endpoints hn ht zero_lt_one
    (EuclideanSpace.basisFun (Fin 2) ℝ) lineKernel_mem lineKernel_solenoidal.div_mem
    (singularShear_current N).1 hi hsol
  have hc := hq.potential shear_potential
  obtain ⟨hj, he⟩ := hq.closed hc
  refine ⟨hsol, hc, ⟨q, hj, he⟩, ?_⟩
  intro hp
  have hs := right_mem_Icc.mpr ht.le
  have hpm : Measurable (p t) := hv.measurable'.of_uncurry_left
  have hpq := hp.unique (he t hs) ⟨hpm, (assigned t hn).1 t, (assigned t hn).2.1 t⟩
    ⟨hj.measurable.of_uncurry_left, hj.nonneg t, hj.mass t hs⟩
  obtain ⟨B, htr⟩ := hq.traces
  have hu : q t =ᵐ[m] fun _ => 1 := by
    refine htr.eq_of_limit hs measurable_const (fun _ => zero_le_one) (by simp) ?_
    exact fun φ _ => tendsto_const_nhds.congr' (hv.pairing t φ)
  have hzero : particleKL (torusVolume 2) (p t) (fun _ => 1) = 0 := by
    rw [particleKL_congr (hpq.trans hu) (ae_eq_refl _)]
    simp [particleKL, densityKL, productDensity]
  have heq : p t = biasedParticle ⟨0, hn⟩ := by ext; simp [p, flow, hn]
  rw [heq, biasedParticle_kl] at hzero
  exact (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < 2 / (N : ℝ))).ne' hzero

end JabinWang.Checks.TerminalLabels
