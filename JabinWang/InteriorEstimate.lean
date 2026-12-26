import JabinWang.InteriorParticle
import JabinWang.InteriorFlux

/-!
# A uniform entropy estimate from interior time tests

The essential first-order size on each shorter slab is bounded by the
size on the full interval. Monotonicity of the coefficient and a countable
exhaustion give a single estimate for the original densities.
-/

namespace JabinWang
open MeasureTheory Set
open scoped RealInnerProductSpace

variable {N d : ℕ} {ρ : ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
  {f : Cell d → ℝ} {κ : KernelDistribution d} {t u σ σN c : ℝ}

theorem entropyUpperBound_mono {H M M' K s : ℝ}
    (hM : M ≤ M') (hK : 0 ≤ K) (hs : 0 ≤ s)
    (h : 0 ≤ entropyUpperBound N H M K σ σN s) :
    entropyUpperBound N H M K σ σN s ≤ entropyUpperBound N H M' K σ σN s := by
  unfold entropyUpperBound at h ⊢
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) ?_
    ((mul_nonneg_iff_of_pos_left (Real.exp_pos _)).mp h) (Real.exp_pos _).le
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM (by positivity)) hs
  · exact add_le_add_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hM (by positivity)) (abs_nonneg _)) _

namespace FirstOrder

theorem size_mono {M : ℝ} (hM : 0 ≤ M)
    (hr : SobolevSlab r (kernelFields 0 0 (canonicalGrad r) (canonicalHess r)) t c M)
    (hut : u ≤ t) : size r u ≤ size r t := by
  refine csInf_le ⟨0, fun _ h => h.1⟩ ⟨firstOrderSize_nonneg _ _ _, ?_⟩
  exact ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hut) (hr.firstOrderSize_bound hM)

theorem constant_mono {E₀ D G G' : ℝ}
    (hσ : 0 < σ) (hc : 0 < c) (hG : 0 ≤ G) (hle : G ≤ G') :
    constant d σ E₀ D c G ≤ constant d σ E₀ D c G' := by
  unfold constant diffusionConstant cost interactionConstant
  gcongr

theorem coefficient_mono (hσ : 0 < σ) (hc : 0 < c) (hle : size r u ≤ size r t) :
    coefficient ρ r f u σ σN c ≤ coefficient ρ r f t σ σN c :=
  mul_le_mul_of_nonneg_left (constant_mono hσ hc (firstOrderSize_nonneg _ _ _) hle) (by norm_num)

theorem Estimate.upper_nonneg (h : Estimate ρ r κ f t σ σN c) (hc : 0 < c)
    {s : ℝ} (hs : s ∈ Icc 0 t) : 0 ≤ upper ρ r κ f t σ σN c s := by
  obtain ⟨_, v, q, _, hq, _, _, _, _, hb⟩ := h
  obtain ⟨hpos, hm, hi, hle⟩ := hb s hs
  exact (particleEntropy_nonneg (hq.nonneg s) (hq.mass s hs)
    (fun x => hc.trans_le (hpos x)) hm hi).trans hle

theorem Estimate.upper_mono (h : Estimate ρ r κ f u σ σN c) (hσ : 0 < σ) (hc : 0 < c)
    (hle : size r u ≤ size r t) {s : ℝ} (hs : s ∈ Icc 0 u) :
    upper ρ r κ f u σ σN c s ≤ upper ρ r κ f t σ σN c s :=
  entropyUpperBound_mono (coefficient_mono hσ hc hle) (kernelNorm_nonneg κ) hs.1
    (h.upper_nonneg hc hs)

theorem upper_continuous : Continuous (upper ρ r κ f t σ σN c) := by
  unfold upper
  exact show Continuous (fun s => entropyUpperBound N _ _ _ σ σN s) from by
    unfold entropyUpperBound
    fun_prop

end FirstOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {F : Cell d → E} {S : Set ℝ}

/-- The same essential size controls the family of all shorter slabs. -/
theorem theorem1_short
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hκ : NegSobolev κ) (hκ' : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e)
    (hr : TorusReference r t c S) (hp : referenceExponent d ∈ S)
    (heq : InteriorFluxEquation κ F r e σ t)
    (hsol : InteriorEntropySolution ρ w e F f κ σN t) :
    ∀ u ∈ Ioo 0 t, FirstOrder.Estimate ρ r κ f u σ σN c ∧
      FirstOrder.size r u ≤ FirstOrder.size r t := by
  have hk := kernelSplit_chosen hκ hκ'
  have hn := norm_le_sum_abs_inner_of_expansion e.orthonormal (fun v => by
    simpa only [real_inner_comm v] using (e.sum_repr' v).symm)
  have hd := (hr.data hp).1
  obtain ⟨M, hM, hs⟩ := hd.slab ht.le (heq.extend ht.le le_rfl hd hκ hκ' e.orthonormal hF) 0 0
  intro u hu
  have hq := heq.spaceTime hu.1 hu.2.le hr hp hκ hκ' e.orthonormal hF
  have hj := hsol.restrict hu.1.le hu.2 e.orthonormal hn hk hF.distributional.externalField.measurable
  exact ⟨theorem1_of_exponent hN hu.1 hσ hσN hc e hκ hκ' hF (hr.restrict hu.2.le) hp hq hj,
    FirstOrder.size_mono hM hs hu.2.le⟩

/-- Theorem 1 almost everywhere under purely local time testing.
Neither a final flux trace nor integrability of the external particle
current through the terminal time is needed. -/
theorem theorem1_interior_ae
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hκ : NegSobolev κ) (hκ' : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e)
    (hr : TorusReference r t c S) (hp : referenceExponent d ∈ S)
    (heq : InteriorFluxEquation κ F r e σ t)
    (hsol : InteriorEntropySolution ρ w e F f κ σN t) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), particleEntropy (torusVolume d) (ρ s) (r s) ≤
      FirstOrder.upper ρ r κ f t σ σN c s := by
  apply ae_Icc_of_interior
  intro u hu
  obtain ⟨h, hle⟩ := theorem1_short hN ht hσ hσN hc e hκ hκ' hF hr hp heq hsol u hu
  filter_upwards [h.1, ae_restrict_mem measurableSet_Icc] with s hs hsu
  exact hs.trans (h.upper_mono hσ hc hle hsu)

end JabinWang
