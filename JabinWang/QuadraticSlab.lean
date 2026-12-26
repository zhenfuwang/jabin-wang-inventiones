import JabinWang.QuadraticEvolution
import JabinWang.InteriorEstimate

/-!
# A common quadratic estimate on shorter time intervals

Use any positive lower bound on the particle diffusivity. The growth
rate depends only on this lower bound, the first spatial norm of the
reference and its positive lower bound, the dimension and the kernel.
-/

namespace JabinWang.FirstOrder
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {t σ σN c θ G : ℝ} {S : Set ℝ}

/-- The factor four comes from the bounded kernel split. -/
noncomputable def quadraticGrowth (κ : KernelDistribution d) (θ c G : ℝ) : ℝ :=
  let K := 4 * kernelNorm κ
  cost d (θ / 2) (G / c) * (K + K ^ 2)

theorem cost_nonneg (d : ℕ) {β : ℝ} (hβ : 0 < β) (g : ℝ) : 0 ≤ cost d β g := by
  unfold cost interactionConstant
  positivity

theorem quadraticGrowth_nonneg (κ : KernelDistribution d) (hθ : 0 < θ) (c G : ℝ) :
    0 ≤ quadraticGrowth κ θ c G := by
  have := kernelNorm_nonneg κ
  exact mul_nonneg (cost_nonneg d (half_pos hθ) _) (by positivity)

/-- The hypothesis on G allows one common bound on all shorter slabs.
A finite exponent suffices. The test and dissipation hypotheses have
no dependence on the chosen reference. -/
theorem quadratic_slab (hN : 0 < N) (ht : 0 < t) (hθ : 0 < θ) (hσN : θ ≤ σN)
    (hc : 0 < c) (e : OrthonormalBasis (Fin d) ℝ E)
    (hκ : NegSobolev κ) (hκ' : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : TorusReference r t c S) (hp : referenceExponent d ∈ S)
    (heq : SpaceTimeFluxEquation κ F r e σ t)
    (hsol : SpaceTimeEntropySolution ρ w e F f κ σN t) (hG : size r t ≤ G) :
    (∀ᵐ s ∂volume.restrict (Icc 0 t), particleEntropy (torusVolume d) (ρ s) (r s) ≤
      shiftedUpper N (particleEntropy (torusVolume d) (ρ 0) (r 0))
        (quadraticGrowth κ θ c G) (viscosityRate σ σN (d * (G / c))) s) ∧
    ∃ q, JointLimit ρ q t ∧ q 0 =ᵐ[Measure.pi (fun _ => torusVolume d)] ρ 0 ∧
      ∀ᵐ s ∂volume.restrict (Icc 0 t), q s =ᵐ[Measure.pi (fun _ => torusVolume d)] ρ s := by
  obtain ⟨hd, A, hA⟩ := hr.data hp
  have hk := kernelSplit_chosen hκ hκ'
  have hn := norm_le_sum_abs_inner_of_expansion e.orthonormal (fun v => by
    simpa only [real_inner_comm v] using (e.sum_repr' v).symm)
  have heq' := heq.toProducts ht.le hd
  have h := hsol.tested ht.le e.orthonormal hn hκ hκ' hF.distributional.externalField.measurable
  have hu := (kernelEntropySolution_iff ht.le e.orthonormal hk).mp h
  have hz := hu.centered ht hc e.orthonormal hn hk hF hd heq'
  have hpos := hθ.trans_le hσN
  obtain ⟨v, Q, hsv, hvi, hva, hvd, hbQ, htests, hevol, hred⟩ :=
    distributional_evolution hN ht hpos hc e hκ hκ' hF hd heq' hA hsol.gradient hz
  have hbal := hz.joint.balance ht hz.measurable hz.nonneg hz.mass
  refine ⟨?_, hbal.jointLimit ht hz.measurable hz.nonneg hz.mass hevol.entropy⟩
  have hP (s) (hs : s ∈ Icc 0 t) : (Q s).FirstOrderBounds (4 * kernelNorm κ) G :=
    { hbQ s hs with gradient_bound := fun i x => ((hbQ s hs).gradient_bound i x).trans hG }
  have hcost : cost d (θ / 2) (size r t / c) ≤ cost d (θ / 2) (G / c) := by
    have hg : 0 ≤ size r t := firstOrderSize_nonneg _ _ _
    unfold cost interactionConstant
    gcongr
  obtain ⟨T, hweak⟩ := hevol.steps
  have hred' : ∀ᵐ s ∂volume.restrict (Icc 0 t), SpatialEstimate (torusVolume d) ρ v
      (densityScore ρ w) e Q (θ / 2) (4 * kernelNorm κ) (cost d (θ / 2) (G / c)) s :=
    (hred _ (half_pos hθ)).mono fun _ hs B hB => hs B (hcost.trans hB)
  have ha := quadratic_ae_of_reduction hN ht.le hpos
    (div_le_div_of_nonneg_right hσN (by norm_num : (0 : ℝ) ≤ 2))
    (mul_nonneg (by norm_num) (kernelNorm_nonneg κ)) (cost_nonneg d (half_pos hθ) (G / c))
    hc e.orthonormal htests.measurable htests.nonneg htests.mass
    (fun s hs => ⟨(hvd s hs).1, hsv.measurable.of_uncurry_left, (hvd s hs).2⟩)
    htests.initial hP hred' hevol.integrable
    (fun _ _ => boundedDiv_bound f (show 0 ≤ divergenceSize f from ENNReal.toReal_nonneg)) hweak
  filter_upwards [ha, hva] with s hs hs'
  rw [← particleEntropy_congr_reference (ρ 0) hvi, ← particleEntropy_congr_reference (ρ s) hs']
  exact hs

end JabinWang.FirstOrder
