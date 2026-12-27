import JabinWang.FisherRate
import JabinWang.GradientUniqueness

/-!
# Independence of the gradient witness in Definition 2

Every witness of (8) yields the same weak gradient in the original
unweighted measure and the same score in the particle measure. The
relative Fisher bound therefore applies with any such witness.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ}
  {w v : Fin N → ℝ × (Fin N → Cell d) → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {t s σN : ℝ}

namespace CompactEntropySolution

variable (ht : 0 < t) (hσ : 0 < σN) (e : OrthonormalBasis (Fin d) ℝ E)
  (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
  (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
  (hw : CompactEntropySolution ρ w e F f κ σN t)
  (hv : CompactEntropySolution ρ v e F f κ σN t)
include ht hσ hk hd hF h0 hw hv

theorem gradient_unique (i : Fin N) :
    w i =ᵐ[(volume.restrict (Ioc 0 t)).prod (Measure.pi fun _ => torusVolume d)] v i := by
  obtain ⟨q, hq, hp, hn⟩ := hw.toProbabilityData.version
  have hi := hq.initial_absolute.symm.trans_ne h0
  have hs := right_mem_Icc.mpr ht.le
  have hu := hw.congr hq
  have hz := hv.congr hq
  exact DistributionGradient.unique e hq.measurable' hp (fun a _ => hn a) hu.gradient hz.gradient
    (hu.limits_closed ht hσ e hk hd hF hi hs).1 (hz.limits_closed ht hσ e hk hd hF hi hs).1 i

theorem score_unique (hs : s ≤ t) (i : Fin N) :
    densityScore ρ w i =ᵐ[particleLaw (Measure.pi fun _ => torusVolume d) ρ s] densityScore ρ v i := by
  apply ae_mono (particleLaw_mono _ ρ hs)
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [hw.gradient_unique ht hσ e hk hd hF h0 hv i] with z hz
  simp only [densityScore, hz]

theorem fisher_unique (r : ℝ → Cell d → ℝ) (hs : s ≤ t) :
    fisherIntegral ρ w e r s = fisherIntegral ρ v e r s := by
  refine congrArg (· / (N : ℝ)) (Finset.sum_congr rfl fun i _ => integral_congr_ae ?_)
  filter_upwards [hw.score_unique ht hσ e hk hd hF h0 hv hs i] with z hz
  simp only [Pi.sub_apply, hz]

end CompactEntropySolution

end JabinWang
