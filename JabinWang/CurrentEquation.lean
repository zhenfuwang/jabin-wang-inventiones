import JabinWang.PrefixEquation

/-!
# When an unrestricted terminal test is admissible

Even testing only functions of a single position, constant in time,
forces integrability of the external current. Thus on a selected trace
the terminal formula with finite regular action has an exact criterion.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {v : ℝ → Cell d → ℝ} {B : ℝ → ℝ} {F : Cell d → E} {f : Cell d → ℝ}
  {κ : KernelDistribution d} {t s σN : ℝ}

theorem ParticleEquationAt.current (e : OrthonormalBasis (Fin d) ℝ E)
    (h : ParticleEquationAt ρ q e F κ σN s)
    [IsFiniteMeasure (particleLaw (Measure.pi fun _ => torusVolume d) ρ s)]
    (hF : StronglyMeasurable F) : ParticleCurrent ρ F s := by
  let μ := particleLaw (Measure.pi fun _ => torusVolume d) ρ s
  have hn := norm_le_sum_abs_inner_of_expansion e.orthonormal (fun v => by
    simpa only [real_inner_comm v] using (e.sum_repr' v).symm)
  intro i
  have hx : Measurable (fun z : ℝ × (Fin N → Cell d) => z.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  suffices he : ExternalTests μ (fun z => z.2 i) F e from
    (integrable_norm_iff (hF.comp_measurable hx).aestronglyMeasurable).mp
      (he.integrable_norm hx hF hn)
  intro φ hφ
  let ψ := fun x : Fin N → Cell d => φ (x i)
  let g := fun z : ℝ × (Fin N → Cell d) => ψ z.2
  have hg : MovingConfiguration g := ⟨(hφ.configuration i).1.comp contDiff_snd,
    fun _ => (hφ.configuration i).2.1⟩
  have hi : Integrable (fun z => deriv (fun a => g (a, z.2)) z.1 +
      σN * jointLaplacian (fun x => g (z.1, x)) z.2) μ :=
    continuous_particle_integrable (hg.time.add (continuous_const.mul hg.laplacian))
  refine ((h g hg).2.1.sub hi).congr (ae_of_all _ fun z => ?_)
  have hd : fderiv ℝ ψ z.2 =
      (fderiv ℝ φ (z.2 i)).comp (ContinuousLinearMap.proj i) :=
    ((hφ.1.differentiable (by simp) (z.2 i)).hasFDerivAt.comp z.2
      (hasFDerivAt_apply i z.2)).fderiv
  simp only [Pi.sub_apply, regularParticleTest, add_sub_cancel_left, movingTest, g]
  rw [Finset.sum_eq_single i]
  · simp only [configurationTest, hd, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Pi.single_eq_same, inner_sum, real_inner_smul_right,
      cellPartial, mul_comm]
  · intro k _ hki
    simp only [configurationTest, hd, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Pi.single_eq_of_ne hki.symm, map_zero, zero_smul,
      Finset.sum_const_zero, inner_zero_right]
  · simp

theorem ClosedEntropySolution.equation_iff_current (ht : 0 < t) (hσ : 0 < σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : StronglyMeasurable F)
    (h : ClosedEntropySolution q w e F f κ σN t)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (hv : ParticleVersion ρ q t) (htr : ClosedTraces ρ q v t B) (hs : s ∈ Icc 0 t) :
    ParticleEquationAt ρ q e F κ σN s ↔ ParticleCurrent ρ F s := by
  refine ⟨fun ha => ?_, h.equation_at ht hσ e hk hd hF h0 hv htr hs⟩
  haveI : IsFiniteMeasure (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) := by
    rw [hv.law hs.2]
    exact particleLaw_finite h.measurable h.nonneg
      (fun u hu => h.mass u (Icc_subset_Icc_right hs.2 hu))
  exact ha.current e hF

end JabinWang
