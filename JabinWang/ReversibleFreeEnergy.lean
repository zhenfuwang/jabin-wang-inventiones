import JabinWang.ReversibleTesting

/-!
# Free energy and relative Fisher dissipation for a gradient interaction
-/

namespace JabinWang

open MeasureTheory Set Finset InteractionFields
open scoped RealInnerProductSpace ENNReal ContDiff

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {F : Cell d → E} {κ : KernelDistribution d}
  {K : Fin d → Cell d → ℝ} {B T s σ : ℝ} {U : (Fin N → Cell d) → ℝ}
  {μ : Measure (ℝ × (Fin N → Cell d))}

theorem ReversibleInteraction.production (h : ReversibleInteraction κ K U B)
    (he : Orthonormal ℝ e) (hp : ParticleTestingData ρ w e 0 T)
    (hs : s ∈ Icc 0 T) (hf : FisherData ρ w s) :
    let M := particleLaw (Measure.pi fun _ => torusVolume d) ρ s
    kernelParticleDivergence M κ = (∫ z, jointLaplacian U z.2 ∂M) ∧
    kernelParticleDivergence M κ = -scoreCross M (densityScore ρ w) (configurationTest e U).grad := by
  intro M
  haveI : IsFiniteMeasure M := particleLaw_finite hp.measurable hp.nonneg
    (fun q hq => hp.mass q (Icc_subset_Icc_right hs.2 hq))
  have ha : RelativeAC M := fun i l hil => relative_ae_particleLaw ρ s i l hil
  obtain ⟨hu,hr⟩ := hp.coordinates he hs hf
  rw [h.split.divergence_eq ha hu hr, (hp.jointScore he hs hf).laplacian hu h.test, h.field e]
  exact ⟨rfl,rfl⟩

/-- With drift ∇U and diffusivity σ the free energy is σ times
absolute entropy minus expected U. Completing the square retains
the entire integrated dissipation. No Gibbs normalization is needed. -/
theorem ReversibleInteraction.free_energy (h : ReversibleInteraction κ K U B)
    (he : Orthonormal ℝ e) (hp : ParticleTestingData ρ w e 0 T)
    (hs : s ∈ Icc 0 T) (hf : FisherData ρ w s) (hσ : 0 ≤ σ)
    (hq : ParticleEquationAt ρ ρ e 0 κ σ s)
    (hd : KernelDissipation ρ w 0 κ σ s) :
    let m := Measure.pi fun _ => torusVolume d
    let M := particleLaw m ρ s
    let J := fun (i : Fin N) z => σ • densityScore ρ w i z
    σ * logPairing m (ρ s) (ρ s) - (∫ x, ρ s x * U x ∂m) +
        scoreEnergy M (J - (configurationTest e U).grad) ≤
      σ * logPairing m (ρ 0) (ρ 0) - (∫ x, ρ 0 x * U x ∂m) := by
  intro m M J
  haveI : IsFiniteMeasure M := particleLaw_finite hp.measurable hp.nonneg
    (fun q hq => hp.mass q (Icc_subset_Icc_right hs.2 hq))
  have hu := (hp.coordinates he hs hf).1
  have hj (i) : MemLp (J i) 2 M := (hu i).const_smul σ
  have hg (i) : MemLp ((configurationTest e U).grad i) 2 M :=
    ((static_configuration h.test).grad_top e i).mono_exponent le_top
  have hb := h.stationary_test he hq
  obtain ⟨hl,hc⟩ := h.production he hp hs hf
  dsimp only at hb
  rw [← hl, forceSquare_integral he h.test, hc] at hb
  have hd' := (kernelDissipation_iff_ceiling hp.measurable hp.nonneg).mp hd
  simp only [entropyCeiling, liftSum, Pi.zero_apply, sum_const_zero, integral_zero,
    sub_zero, hc, sub_neg_eq_add] at hd'
  have hu' : scoreEnergy M J = σ^2 * scoreEnergy M (densityScore ρ w) := by
    simp only [scoreEnergy, J, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      integral_const_mul, mul_sum]
  have hc' : scoreCross M J (configurationTest e U).grad =
      σ * scoreCross M (densityScore ρ w) (configurationTest e U).grad := by
    simp only [scoreCross, J, real_inner_smul_left, integral_const_mul, mul_sum]
  rw [scoreEnergy_sub hj hg, hu', hc']
  unfold M m
  linarith only [mul_le_mul_of_nonneg_left hd' hσ, hb]

end JabinWang
