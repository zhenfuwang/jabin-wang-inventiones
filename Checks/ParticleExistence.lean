import Checks.Parity
import Checks.IncompressibleEnergy
import Checks.GibbsTheorem
import JabinWang.Proposition1

/-!
# Proposition 1 for a singular interaction and a vacuum of positive volume

For every positive particle count, a discontinuous initial law of
entropy log 2 evolves under a line-supported interaction. Both the
symmetry and the energy bound hold at every time on the closed interval.
-/

namespace JabinWang.Checks.Parity
open MeasureTheory Set
open scoped ENNReal

theorem singular {N : ℕ} {σ T : ℝ} (hN : 0 < N) (hσ : 0 < σ) (hT : 0 < T) :
    let m := Measure.pi (fun _ : Fin N => torusVolume 2)
    m.real {x | initial N x = 0} = 1 / 2 ∧
    frobeniusNegativeNorm lineKernel = 1 / 2 ∧
    ∃ ρ w, Proposition1Solution (initial N) ρ w shearBasis 0 0 lineKernel σ σ T ∧
      ∀ s ∈ Icc 0 T, ExchangeableDensity (torusVolume 2) (ρ s) ∧
        absoluteKL m (ρ s) + ENNReal.ofReal (σ / 2) * totalFisher ρ w s ≤
          ENNReal.ofReal (Real.log 2) := by
  intro m
  have hk := lineKernel_solenoidal.div_mem
  have hf := zero_field shearBasis
  obtain ⟨ρ,w,h⟩ := proposition1 hN hT hσ le_rfl (EuclideanSpace.basisFun (Fin 2) ℝ)
    lineKernel_mem hk hf MemLp.zero (nonneg N) (mass hN) (entropy hN).1
  refine ⟨vacuum hN,lineKernel_frobenius,ρ,w,h,fun s hs =>
    ⟨h.symmetric (exchangeable N) s hs,?_⟩⟩
  have he : absoluteKL m (ρ 0) = ENNReal.ofReal (Real.log 2) := by
    rw [← (entropy hN).2, ENNReal.ofReal_toReal (entropy hN).1]
    exact densityKL_congr h.initial_law (ae_eq_refl _)
  have hb := h.energy hσ le_rfl shearBasis_orthonormal lineKernel_mem hk hf hs
  dsimp only [EntropyFisherBound] at hb
  rwa [he, lineKernel_solenoidal.production_zero, mul_zero, ENNReal.ofReal_zero, add_zero] at hb

end JabinWang.Checks.Parity
