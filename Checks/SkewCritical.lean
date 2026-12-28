import Checks.FormCritical
import JabinWang.SkewBoundedApproximation
import JabinWang.SkewInterfaceNorm

/-!
# Singular layers in a compressing inverse square flow
-/

namespace JabinWang

namespace Checks.ShearBoundary

open MeasureTheory Filter Set Shear Waves Skew
open scoped ENNReal Topology RealInnerProductSpace

noncomputable section

variable {N : ℕ} {T σ : ℝ} {U : Ultrafilter ℕ}

/-- The compressing direction also separates the two hyperplanes. -/
def layers : Potential 4 := Potential.band 0 1 (1/2)

theorem layers_singular :
    ¬ ∃ g : Cell 4 → ℝ, Integrable g (torusVolume 4) ∧
      ∀ φ, PeriodicTest φ → potentialKernel layers.coeff 0 φ =
        ∫ x, g x * φ x ∂torusVolume 4 :=
  Potential.band_singular (m := 3) (i := 0) (j := 1) (by decide) (by constructor <;> norm_num)

/-- A nonzero interaction with nonzero divergence, a compressing drift
outside weak L² and a pair of singular layers. Each approximant uses
the original equation and every superlinear velocity moment diverges. -/
theorem critical_layers (hU : (U : Filter ℕ) ≤ atTop)
    (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ)
    {p : State N 3 → ℝ} (hp : FiniteEntropyDensity (base N 3) p) :
    ∃ G r ρ y w,
      BoundedApproximation U layers p r ρ y w basis G criticalCompression compressionRate
        crossKernel σ σ T ∧
      ∀ s : ℝ, 1 < s → Tendsto
        (fun n => ∫ x, ‖(G n + layers.velocity basis n) x‖ ^ s ∂torusVolume 4)
        atTop atTop := by
  obtain ⟨G,r,ρ,y,w,h⟩ := bounded_approximation layers hU hN hT hσ le_rfl basis
    cross_data.1 cross_data.2.1 criticalCompression_div criticalCompression_form
    hp.nonneg hp.mass ((absoluteKL_formula hp.nonneg hp.mass).1.mpr hp.finite)
  refine ⟨G,r,ρ,y,w,h,fun s hs => ?_⟩
  exact Potential.band_moments (m := 3) (i := 0) (j := 1) (a := 1/2) (by decide)
    (by constructor <;> norm_num) basis.orthonormal (criticalCompression_div.component_integrable 0)
    h.bounded (fun _ => layers.field_limit basis.orthonormal criticalCompression_div h.fields 0) hs

end

end Checks.ShearBoundary

end JabinWang
