import Checks.SkewEstimate
import Checks.InitialShearUnrestricted
import JabinWang.Theorem1SkewInitial

/-!
# Infinite initial speed and comparison along the constructed evolution
-/

namespace JabinWang

namespace Checks.SkewStrip

open MeasureTheory Filter Set Inviscid Skew StripCollision
open scoped ENNReal RealInnerProductSpace

noncomputable section

open Existence InitialShear

/-- The ordinary current has divergent initial speed and divergent short
time averages. Its integral over the whole slab is finite. The same law
handles the two interfaces, the line interaction and the rough reference. -/
theorem prescribed {N : ℕ} {σ τ T : ℝ} (hN : 0 < N) (hT : 0 < T)
    (hσ : 0 < σ) (hle : σ ≤ τ) :
    ∃ q w, Constructed strip (initial N 1) q w shearBasis (shearField singularProfile)
        0 lineKernel τ T ∧
      (∀ s ∈ Icc 0 T, ExchangeableDensity (torusVolume 2) (q s)) ∧
      (∀ i, Current q T i) ∧
      QuadraticEstimate q q (Lacunary.density σ) (Lacunary.density σ)
        lineKernel T σ τ (1/2) ∧
      (∀ s ∈ Icc 0 T, particleKL (torusVolume 2) (q s) (Lacunary.density σ s) ≤
        FirstOrder.extendedUpper q (Lacunary.density σ) lineKernel 0 T σ τ (1/2) s) := by
  have hi := finite hN (1 : Fin 2)
  have hF := (singularShear_current N).1
  have hτ := hσ.trans_le hle
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  obtain ⟨q,w,h,hall⟩ := theorem1_skew_from_initial_of_multiplier strip hN hT hτ e
    lineKernel_mem lineKernel_solenoidal.div_mem hF (FieldMultiplier.of_absolute e hF potential)
    hi.1.nonneg hi.1.mass (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hi.2)
  obtain ⟨v,hv,_⟩ := hall hσ hle (show (0:ℝ) < 1/2 by norm_num)
    (Lacunary.reference hσ.le T) (reference hσ.le hT.le)
  exact ⟨q,w,h,h.symmetric (symmetric _ _),
    fun i => Current.of_law hT h.selected.version h.limit h.initial_law i (h.current i).norm,
    hv.continuous hT hτ (Lacunary.continuous hσ.le).continuousOn
      (h.limit.jointTraceContinuous hT)⟩

end

end Checks.SkewStrip

end JabinWang
