import Checks.LabelPersistence
import JabinWang.MeanChaos

/-!
# A persistent exceptional marginal inside a convergent random sample
-/

namespace JabinWang
namespace Checks.Labels
open MeasureTheory Set Real
open scoped ENNReal RealInnerProductSpace

variable {N : ℕ}

/-- For the same solution, a chosen pair has order-one error at every
time while sampling uniformly gives a vanishing root mean square error. -/
theorem exceptional_pair (a : Fin 2 ↪ Fin N) :
    ∃ ρ w, Proposition1Solution (initial a) ρ w shearBasis 0 0 kernel diffusivity diffusivity 1 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ENNReal.ofReal (2 / 5) ≤
        eLpNorm (marginalDensity (torusVolume 2) a (ρ s) - fun _ => 1)
          1 (Measure.pi fun _ => torusVolume 2)) ∧
      ∀ k, 0 < k → k ≤ N → intervalRMSError k ρ (fun _ _ => 1) 1 ≤
        ENNReal.ofReal (sqrt (2 * k) / sqrt N) := by
  obtain ⟨ρ,w,h,hE,hp⟩ := persistence a
  refine ⟨ρ,w,h,hp,fun k hk hle => iSup₂_le fun s hs => ?_⟩
  have hl : particleKL (torusVolume 2) (ρ s) (fun _ => 1) ≤ ENNReal.ofReal (1 / N) :=
    (particleKL_le_intervalKL (v := fun _ _ => 1) hs).trans hE
  have hu := rmsMarginalError_le hk hle (ae_of_all _ (h.nonneg s)) (h.mass s hs)
    h.measurable.of_uncurry_left (fun _ => zero_lt_one) measurable_const (by simp)
  refine hu.trans ((ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left hl (zero_le _))
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_)
  simpa only [mul_one] using marginalError_rate_constant k N zero_le_one

end Checks.Labels

end JabinWang
