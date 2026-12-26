import JabinWang.IntegrableKernel
import JabinWang.CompactEntropy

/-!
# Function kernels in the particle equation and the entropy inequality

A weak density gradient and finite Fisher information suffice to
identify the two particle actions. The argument is independent of
the particle equation and therefore also applies when that equation
is supplied with ordinary pair integrals.
-/

namespace JabinWang
open MeasureTheory Set Finset Filter
open scoped RealInnerProductSpace Topology

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {κ : KernelDistribution d} {s t : ℝ}
  {μ : Measure (ℝ × (Fin N → Cell d))} {φ : ℝ × (Fin N → Cell d) → ℝ}
  {K : Fin d → Cell d → ℝ} {D : Cell d → ℝ}

/-- Coordinate identities used by both (6) and (8). -/
def PairTests (μ : Measure (ℝ × (Fin N → Cell d))) (e : Fin d → E) : Prop :=
  IsFiniteMeasure μ ∧ RelativeAC μ ∧ ∃ u : Fin N → ℝ × (Fin N → Cell d) → E,
    (∀ i, MemLp (u i) 2 μ) ∧
    (∀ i l, i ≠ l → ∀ j, RelativeCoordinate μ i l j (fun _ => 1)
      (fun z => ⟪u i z, e j⟫)) ∧
    ∀ φ, MovingConfiguration φ → RelativeTestData μ u e (movingTest e φ)

theorem ProbabilityData.pairTests (h : ProbabilityData ρ t)
    (he : Orthonormal ℝ e) (hw : DistributionGradient ρ w e t)
    (hf : ∀ᵐ q ∂volume.restrict (Icc 0 t), FisherData ρ w q)
    (hs : s ∈ Icc 0 t) (hi : FisherData ρ w s) :
    PairTests (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) e := by
  obtain ⟨q, hv, hp, hm⟩ := h.version
  rw [hv.law hs.2]
  have hq : ∀ᵐ a ∂volume.restrict (Icc 0 t), FisherData q w a := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hf] with a ha hfa
    exact hv.fisher ha.2 hfa
  have hm' := fun a (_ : a ∈ Icc 0 t) => hm a
  have hg := (hw.congr hv).slices hv.measurable' hp hm' he hq
  have hu := (((hv.fisher hs.2 hi).gradient hs hv.measurable' hp hm' he hg).score
    hv.measurable' hp).1
  have hj := jointScore_particleSlice hv.measurable' hp
    (fisherGradient_of_joint hv.measurable' hp hm' he hq hg) hg
  haveI := particleLaw_finite (s := s) hv.measurable' hp (fun a _ => hm a)
  refine ⟨inferInstance, fun i l hil => relative_ae_particleLaw q s i l hil,
    densityScore q w, hu, fun i l hil j => ?_, fun _ hφ =>
      hφ.relative he hv.measurable' hp hm' hq hg hs hu⟩
  exact relativeCoordinate_time hv.measurable' hp hs (integrable_const _)
    (((hu i).integrable (by norm_num)).inner_const (𝕜 := ℝ) (e j))
    (hj.mono fun _ ha => ha.relative i l hil j)

/-- The classical interaction on a moving test in (6). -/
noncomputable def functionInteraction (μ : Measure (ℝ × (Fin N → Cell d)))
    (K : Fin d → Cell d → ℝ) (e : Fin d → E) (φ : ℝ × (Fin N → Cell d) → ℝ) : ℝ :=
  ∑ i, ∑ j, pairRow μ i (fun z => ⟪(movingTest e φ).grad i z, e j⟫) (K j)

/-- The classical divergence contribution to (8). -/
noncomputable def functionDivergence (μ : Measure (ℝ × (Fin N → Cell d)))
    (D : Cell d → ℝ) : ℝ := ∑ i, pairRow μ i (fun _ => 1) D

theorem PairTests.interaction (h : PairTests μ e)
    (hk : NegSobolev κ) (hK : ∀ j, KernelDensity κ j (K j)) (hφ : MovingConfiguration φ)
    (hi : ∀ i j, PairIntegrable μ i (fun z => ⟪(movingTest e φ).grad i z, e j⟫) (K j)) :
    particleInteraction μ κ e φ = functionInteraction μ K e φ := by
  obtain ⟨hfin, ha, u, _, _, ht⟩ := h
  have hr := ht φ hφ
  let T := movingTest e φ
  let H := weightedTestDerivative e u T.grad ((torusTests N e).hessian T)
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    (hK j).particleAction_eq (H := fun a => H i (finProdFinEquiv (j, a))) hk ha i
      (((hr.1 i).inner_const (𝕜 := ℝ) (e j)).integrable le_top)
      (fun _ => hr.2.1 i _) ?_ (hi i j)
  intro l hil a
  simpa only [Equiv.symm_apply_apply] using hr.2.2 i l hil (finProdFinEquiv (j, a))

theorem PairTests.divergence (h : PairTests μ e)
    (hd : NegSobolev (kernelDiv κ)) (hD : KernelDensity (kernelDiv κ) () D)
    (hi : ∀ i, PairIntegrable μ i (fun _ => 1) D) :
    kernelParticleDivergence μ κ = functionDivergence μ D := by
  obtain ⟨hfin, ha, u, hu, hr, _⟩ := h
  refine sum_congr rfl fun i _ => hD.particleAction_eq (H := fun j z => ⟪u i z, e j⟫)
    hd ha i (integrable_const 1) ?_ (hr i) (hi i)
  exact fun j => ((hu i).integrable (by norm_num)).inner_const (𝕜 := ℝ) (e j)

end JabinWang
