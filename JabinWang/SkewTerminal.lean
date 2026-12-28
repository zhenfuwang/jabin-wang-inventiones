import JabinWang.SkewPrefix
import JabinWang.CurrentTraces

/-!
# The current criterion at the terminal time for the skew particle equation
-/

namespace JabinWang

open MeasureTheory Filter Inviscid
open Set (Icc Ioc Ico Ioo)
open Finset
open Existence (Config SpaceTime base region dx dx_moving moving_top)
open scoped RealInnerProductSpace ENNReal Topology

noncomputable section

namespace Skew

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q ρ : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s T σ τ c B C R G h : ℝ} {p a b : ℝ × Cell d → ℝ}
  {g : ℝ → Fin d → Cell d → ℝ} {u : ℕ → ℝ → Fin d → Cell d → ℝ}

variable {A : Potential d} {φ : SpaceTime N d → ℝ} {η : ℝ → ℝ}
  {K θ ξ β : ℝ}

theorem EquationAt.current (e : OrthonormalBasis (Fin d) ℝ E)
    (h : EquationAt A q w e F κ τ s)
    [IsFiniteMeasure (particleLaw (Measure.pi fun _ => torusVolume d) q s)]
    (hF : StronglyMeasurable F) : ParticleCurrent q F s := by
  let μ := particleLaw (Measure.pi fun _ => torusVolume d) q s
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
      τ * jointLaplacian (fun x => g (z.1, x)) z.2) μ :=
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

theorem Selected.equation_iff_current (hT : 0 < T)
    (e : OrthonormalBasis (Fin d) ℝ E) (hk : KernelSplit κ W U K) (hF : StronglyMeasurable F)
    (h : Selected A ρ q w e F f κ τ T) (hs : s ∈ Icc 0 T) :
    EquationAt A q w e F κ τ s ↔ ParticleCurrent ρ F s := by
  have hn := norm_le_sum_abs_inner_of_expansion e.orthonormal (fun v => by
    simpa only [real_inner_comm v] using (e.sum_repr' v).symm)
  rw [h.version.current_iff hs.2]
  have ht := h.prepared.testing
  haveI := particleLaw_finite ht.measurable ht.nonneg
    (fun u hu => ht.mass u (Set.Icc_subset_Icc_right hs.2 hu))
  exact ⟨fun he => he.current e hF,h.equation_at hT e.orthonormal hn hk hF hs⟩

/-- Finite current up to the endpoint identifies the terminal cluster and
gives continuity against all bounded measurable observables up to that time. -/
theorem Selected.jointLimit_of_current (h : Selected A ρ q w e F f κ τ T) (hT : 0 < T)
    (he : Orthonormal ℝ e) (hn : ∀ v : E, ‖v‖ ≤ ∑ j, |⟪v,e j⟫|)
    (hk : KernelSplit κ W U K) (hF : StronglyMeasurable F) (hi : ParticleCurrent ρ F T) :
    JointLimit ρ q T := by
  have ht := h.prepared.testing
  have hb := h.prepared.balance_of_current hT he hn hF hk (Set.right_mem_Icc.mpr hT.le)
    ((h.version.current_iff le_rfl).mp hi)
  obtain ⟨p,hp,_⟩ := hb.jointLimit hT ht.measurable ht.nonneg ht.mass h.prepared.uniform
  obtain ⟨_,htr⟩ := h.traces
  exact htr.of_jointLimit (h.version.symm.jointLimit hp)

end Skew

end

end JabinWang
