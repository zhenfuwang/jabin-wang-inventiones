import JabinWang.CanonicalRegularization

/-!
# Ordinary integrals along any admissible approximation

For a fixed law with finite Fisher information, each smooth kernel and
its classical divergence can be integrated directly. In the limit these
integrals give the intrinsic distributional actions. A compact time
cutoff only needs the Fisher information on a shorter interval.
-/

namespace JabinWang
open MeasureTheory Filter Finset Set
open scoped RealInnerProductSpace Topology ENNReal

variable {d N : ℕ} {κ : KernelDistribution d} {L : ℕ → Fin d → Cell d → ℝ}
  {μ : Measure (ℝ × (Fin N → Cell d))} {b : ℝ × (Fin N → Cell d) → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {φ : ℝ × (Fin N → Cell d) → ℝ}
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {F : Cell d → E} {f : Cell d → ℝ} {t s σN : ℝ}

theorem PeriodicTest.pair_integrable {k : Cell d → ℝ} (h : PeriodicTest k)
    (hb : Integrable b μ) (i : Fin N) : PairIntegrable μ i b k := by
  intro l _
  have hx : Measurable (fun z : ℝ × (Fin N → Cell d) => z.2 i - z.2 l) := by fun_prop
  obtain ⟨B, hB⟩ := h.bounded
  exact hb.mul_of_top_left (memLp_top_of_bound (h.1.continuous.measurable.comp hx).aestronglyMeasurable
    B (ae_of_all _ fun _ => hB _))

namespace SmoothKernelApproximation

theorem drift (h : SmoothKernelApproximation L κ)
    (ht : PairTests μ e) (hφ : MovingConfiguration φ) :
    Tendsto (fun n => functionInteraction μ (L n) e φ) atTop
      (𝓝 (particleInteraction μ κ e φ)) := by
  refine (h.convergence.drift ht hφ).congr' (Eventually.of_forall fun n =>
    ht.interaction (h.convergence.terms n).1 (integrableKernel_of_smooth (h.smooth n)).density hφ ?_)
  obtain ⟨hfin, _, _, _, _, hw⟩ := ht
  exact fun i j => (h.smooth n j).pair_integrable
    ((((hw φ hφ).1 i).inner_const (𝕜 := ℝ) (e j)).integrable le_top) i

theorem production (h : SmoothKernelApproximation L κ) (ht : PairTests μ e) :
    Tendsto (fun n => functionDivergence μ (classicalDivergence (L n))) atTop
      (𝓝 (kernelParticleDivergence μ κ)) := by
  haveI := ht.1
  exact (h.convergence.production ht).congr' (Eventually.of_forall fun n =>
    ht.divergence (h.convergence.terms n).2 (integrableKernel_of_smooth (h.smooth n)).divergence
      ((classicalDivergence_test (h.smooth n)).pair_integrable (integrable_const 1)))

/-- Before proving the closed-interval estimate, use only a good prefix
strictly containing the support of the test. -/
theorem compact_drift (h : SmoothKernelApproximation L κ)
    (ht : 0 < t) (hp : ProbabilityData ρ t) (he : Orthonormal ℝ e)
    (hw : DistributionGradient ρ w e t)
    (hf : ∀ᵐ q ∂volume.restrict (Icc 0 t), FisherData ρ w q)
    (hφ : MovingConfiguration φ) (hc : CompactTime t φ) :
    let ν := particleLaw (Measure.pi fun _ => torusVolume d) ρ t
    Tendsto (fun n => functionInteraction ν (L n) e φ) atTop
      (𝓝 (particleInteraction ν κ e φ)) := by
  obtain ⟨a, ha, hz⟩ := hc.cut ht
  obtain ⟨u, hu, hu'⟩ := (Measure.dense_of_ae (ae_imp_of_ae_restrict hf)).exists_mem_open
    isOpen_Ioo (nonempty_Ioo.mpr ha.2)
  have hs : u ∈ Icc 0 t := ⟨ha.1.le.trans hu'.1.le, hu'.2.le⟩
  have hg (i j) : ∀ z, u < z.1 → ⟪(movingTest e φ).grad i z, e j⟫ = 0 := by
    intro z hq
    exact (congrArg (fun v => ⟪v, e j⟫)
      (movingTest_grad_zero (e := e) (hz z.1 (hu'.1.trans hq)) i z.2)).trans (inner_zero_left _)
  have hb := h.drift (hp.pairTests he hw hf hs (hu hs)) hφ
  simp only [particleInteraction, functionInteraction, particleAction,
    fun i j => pairRow_extend (ρ := ρ) hs.2 (hg i j)]
  exact hb

/-- At finite initial entropy both limits hold for all endpoints, even
for tests without a terminal cutoff. -/
theorem closed (h : SmoothKernelApproximation L κ)
    (ht : 0 < t) (hσ : 0 < σN) (e : OrthonormalBasis (Fin d) ℝ E)
    (hF : BoundedDivergence F f e) (hp : CompactEntropySolution ρ w e F f κ σN t)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞) (hs : s ∈ Icc 0 t) :
    let μ := particleLaw (Measure.pi fun _ => torusVolume d) ρ s
    (∀ φ, MovingConfiguration φ → Tendsto (fun n => functionInteraction μ (L n) e φ)
      atTop (𝓝 (particleInteraction μ κ e φ))) ∧
    Tendsto (fun n => functionDivergence μ (classicalDivergence (L n)))
      atTop (𝓝 (kernelParticleDivergence μ κ)) := by
  obtain ⟨hk, hd⟩ := h.convergence.limit
  have hf := fun u hu => (hp.limits_closed ht hσ e hk hd hF h0 (s := u) hu).1
  have hh := hp.toProbabilityData.pairTests e.orthonormal hp.gradient
    ((ae_restrict_mem measurableSet_Icc).mono hf) hs (hf s hs)
  exact ⟨fun _ hφ => h.drift hh hφ, h.production hh⟩

end SmoothKernelApproximation
end JabinWang
