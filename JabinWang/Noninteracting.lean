import JabinWang.Theorem1Quadratic
import JabinWang.DivergenceFreeKernel

/-!
# The noninteracting limit of Theorem 1

The retained shift cancels exactly. Equal diffusivities give contraction
from the initial time and preserve a product law, even for external
velocities that are only controlled through their weak divergence.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {d N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {σ σN t c : ℝ}

theorem PotentialSize.zero {ι : Type*} : PotentialSize (0 : CellAction d ι) 0 := by
  refine ⟨le_rfl, 0, ?_, fun _ _ => ⟨measurable_const, fun _ _ => rfl, by simp⟩⟩
  intro i φ _
  simp

theorem NegSobolev.zero {ι : Type*} : NegSobolev (0 : CellAction d ι) :=
  ⟨0, PotentialSize.zero⟩

theorem DivergenceFreeKernel.zero : DivergenceFreeKernel (0 : KernelDistribution d) := by
  intro φ _
  simp [kernelDiv]

theorem kernelNorm_zero : kernelNorm (0 : KernelDistribution d) = 0 :=
  DivergenceFreeKernel.zero.norm_eq.trans
    (le_antisymm PotentialSize.zero.norm_le (negativeNorm_nonneg _))

theorem QuadraticEstimate.no_interaction (hu : QuadraticEstimate ρ q r v κ t σ σN c)
    (hN : 0 < N) (hσN : 0 < σN) (hk : kernelNorm κ = 0) :
    let L := d * (FirstOrder.size r t / c)
    ∀ s ∈ Icc 0 t, particleKL (torusVolume d) (q s) (v s) ≤
      particleKL (torusVolume d) (ρ 0) (r 0) + ENNReal.ofReal (viscosityRate σ σN L * s) := by
  intro L s hs
  have h := hu _ hσN le_rfl s hs
  have hfin : (1 : ℝ≥0∞) / N ≠ ∞ :=
    (ENNReal.div_lt_top ENNReal.one_ne_top (by exact_mod_cast hN.ne')).ne
  apply ENNReal.le_of_add_le_add_right hfin
  rw [add_right_comm _ (ENNReal.ofReal _)]
  simpa [FirstOrder.quadraticGrowth, hk, L] using h

/-- No additive particle error for K = 0, with the full entropy
inequality (8) on the same representatives. -/
theorem theorem1_noninteracting (hN : 0 < N) (ht : 0 < t) (hσN : 0 < σN) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hF : BoundedDivergence F f e) (hr : TorusReference r t c)
    (heq : CompactFluxEquation 0 F r e σ t)
    (hsol : EntropySolution ρ e F f 0 σN t) :
    let L := d * (FirstOrder.size r t / c)
    ∃ v q w, ReferenceVersion r v t c ∧ TorusReference v t c ∧ SpaceTimeFluxEquation 0 F v e σ t ∧
      ParticleVersion ρ q t ∧ CompactEntropySolution ρ w e F f 0 σN t ∧
      ClosedEntropySolution q w e F f 0 σN t ∧
      ∀ s ∈ Icc 0 t, particleKL (torusVolume d) (q s) (v s) ≤
        particleKL (torusVolume d) (ρ 0) (r 0) +
          ENNReal.ofReal ((σ - σN) ^ 2 / (2 * σN) * L ^ 2 * s) := by
  intro L
  obtain ⟨v, hv⟩ := theorem1_quadratic_uniform ht hc e NegSobolev.zero
    DivergenceFreeKernel.zero.div_mem hF hr (referenceExponent_mem d) heq
  obtain ⟨q, w, hp, hw, hcl, hu, _⟩ := hv.estimate hN hσN hsol
  exact ⟨v, q, w, hv.toReferenceVersion, hv.regularity, hv.equation, hp, hw, hcl,
    hu.no_interaction hN hσN kernelNorm_zero⟩

/-- Exact propagation of the prescribed product, without assuming any
symmetry of the particle solution. -/
theorem theorem1_product (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hF : BoundedDivergence F f e) (hr : TorusReference r t c)
    (heq : CompactFluxEquation 0 F r e σ t)
    (hsol : EntropySolution ρ e F f 0 σ t)
    (hi : ρ 0 =ᵐ[Measure.pi (fun _ => torusVolume d)] productDensity N (r 0)) :
    (∀ᵐ s ∂volume.restrict (Icc 0 t),
      ρ s =ᵐ[Measure.pi (fun _ => torusVolume d)] productDensity N (r s)) ∧
    ∃ v q w, ReferenceVersion r v t c ∧ ParticleVersion ρ q t ∧
      ClosedEntropySolution q w e F f 0 σ t ∧
      ∀ s ∈ Icc 0 t, q s =ᵐ[Measure.pi (fun _ => torusVolume d)] productDensity N (v s) := by
  obtain ⟨v, q, w, hv, _, _, hq, hw, hcl, hb⟩ :=
    theorem1_noninteracting hN ht hσ hc e hF hr heq hsol
  have hp : ∀ᵐ x ∂torusVolume d, 0 ≤ r 0 x :=
    (show v 0 =ᵐ[torusVolume d] r 0 from ae_restrict_of_ae hv.initial).mono
      fun x hx => (hv.pos (left_mem_Icc.mpr ht.le) x).le.trans_eq hx
  have h0 := (particleKL_eq_zero_iff hw.initial.1 hw.initial.2 hp hr.initial).mpr hi
  have hz (s) (hs : s ∈ Icc 0 t) : particleKL (torusVolume d) (q s) (v s) = 0 := by
    apply le_bot_iff.mp
    simpa [h0] using hb s hs
  refine ⟨?_, v, q, w, hv, hq, hcl, fun s hs => ?_⟩
  · filter_upwards [hv.agree, hq.agree, hw.probability, ae_restrict_mem measurableSet_Icc]
      with s ha hd hprob hs
    have he : v s =ᵐ[torusVolume d] r s := ae_restrict_of_ae ha
    have hrp := he.mono fun x hx => (hv.pos hs x).le.trans_eq hx
    have hrm := (integral_congr_ae he.symm).trans (hv.density s hs).2
    apply (particleKL_eq_zero_iff hprob.1 hprob.2 hrp hrm).mp
    rw [particleKL_congr hd he.symm, hz s hs]
  · exact (particleKL_eq_zero_iff (ae_of_all _ (hcl.nonneg s)) (hcl.mass s hs)
      (ae_of_all _ fun x => (hv.pos hs x).le) (hv.density s hs).2).mp (hz s hs)

end JabinWang
