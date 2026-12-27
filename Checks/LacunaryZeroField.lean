import Checks.LacunaryFlux

/-!
# The same rough heat solution with the line kernel and zero external field
-/

namespace JabinWang.Checks.Parity
open MeasureTheory Real Set Filter
open scoped ENNReal Topology RealInnerProductSpace ContDiff

variable {N k : ℕ} {r : Cell 2 → ℝ} {T t : ℝ}

open SingularFlow

theorem velocity_zero (s : ℝ) (x : Cell 2) (j : Fin 2) :
    torusVelocity lineKernel 0 (Lacunary.density 1) shearBasis s j x =
      if j = 0 then Lacunary.density 1 s x - 1 else 0 := by
  have hz : kernelConvolution lineKernel 1 (Lacunary.density 1 s) x = 0 := by
    unfold kernelConvolution
    apply Tendsto.limUnder_eq
    simp [lineKernel]
  fin_cases j <;> simp [torusVelocity, Fin.sum_univ_two, Lacunary.line_value zero_le_one,
    hz, real_inner_smul_left, orthonormal_iff_ite.mp shearBasis_orthonormal]

theorem flux_zero (s : ℝ) {ψ : Cell 2 → ℝ} (hψ : PeriodicTest ψ) :
    cellFluxAction (Lacunary.density 1 s)
      (torusVelocity lineKernel 0 (Lacunary.density 1) shearBasis s) 1 ψ =
    cellFluxAction (Lacunary.density 1 s)
      (torusVelocity lineKernel (shearField singularProfile) (Lacunary.density 1) shearBasis s) 1 ψ := by
  have hc : Continuous (Lacunary.density 1 s) :=
    (Lacunary.continuous zero_le_one).comp (f := fun x : Cell 2 => (s,x))
      (continuous_const.prodMk continuous_id)
  have hi := cell_integrable hc
  have hu : Integrable (fun x => Lacunary.density 1 s x * (Lacunary.density 1 s x - 1))
      (torusVolume 2) := cell_integrable (hc.mul (hc.sub continuous_const))
  have ha := Lacunary.horizontal hu (fun _ _ h => by rw [Lacunary.vertical h]) hψ
  have hb := Lacunary.horizontal hi (fun _ _ h => Lacunary.vertical h _ _) (hψ.partial 0)
  rw [Lacunary.flux zero_le_one s hψ]
  simp [cellFluxAction, Fin.sum_univ_two, velocity_zero, ha, hb]

theorem equation_zero (hT : 0 ≤ T) :
    SpaceTimeFluxEquation lineKernel 0 (Lacunary.density 1) shearBasis 1 T := by
  intro φ hφ hper hend
  unfold FluxTestIdentity
  simp_rw [fun s => flux_zero s (periodic_slice hφ hper s)]
  exact Lacunary.equation zero_le_one hT φ hφ hper hend

end JabinWang.Checks.Parity
