import JabinWang.CompactEntropy

/-!
# Existence of both singular actions of Definition 2

The same density and weak gradient that appear in (8) give convergence
of the regularized interactions. The estimate does not use values of
a limit operator at a divergent sequence in the finite-entropy case.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Topology

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {t σN : ℝ} {μ : Measure (ℝ × (Fin N → Cell d))}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ} {K : ℝ}

/-- Each component of the distributional divergence term is a limit. -/
def DivergenceLimits (μ : Measure (ℝ × (Fin N → Cell d))) (κ : KernelDistribution d) : Prop :=
  ∀ i, Tendsto (fun n => pairRow μ i (fun _ => 1) (regularizedAction (kernelDiv κ) () n))
    atTop (𝓝 (particleAction μ (kernelDiv κ) () i (fun _ => 1)))

theorem KernelSplit.divergenceLimits [IsFiniteMeasure μ] (hk : KernelSplit κ W U K)
    {u : Fin N → ℝ × (Fin N → Cell d) → E} (ha : RelativeAC μ)
    (hu : ∀ i, MemLp (u i) 2 μ)
    (hr : ∀ i l, i ≠ l → ∀ j, RelativeCoordinate μ i l j (fun _ => 1)
      (fun z => ⟪u i z, e j⟫)) :
    DivergenceLimits μ κ := by
  intro i
  have hi (j) := ((hu i).integrable (by norm_num)).inner_const (𝕜 := ℝ) (e j)
  have h := hk.tendsto_divAction (H := fun j z => ⟪u i z, e j⟫) ha i (integrable_const 1)
    hi (hr i)
  unfold particleAction
  rw [h.limUnder_eq]
  exact h

/-- Convergence of the regularizations in (6) and (8) for the supplied
densities, allowing the probability assumptions to hold almost everywhere. -/
theorem CompactEntropySolution.limits (ht : 0 < t) (hσ : 0 < σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : StronglyMeasurable F)
    (h : CompactEntropySolution ρ w e F f κ σN t)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞) :
    let m := Measure.pi (fun _ : Fin N => torusVolume d)
    (∀ φ, MovingConfiguration φ → CompactTime t φ →
      PairLimits (particleLaw m ρ t) κ e (movingTest e φ)) ∧
    ∀ᵐ s ∂volume.restrict (Icc 0 t), DivergenceLimits (particleLaw m ρ s) κ := by
  intro m
  obtain ⟨q, hv, hq⟩ := (weakEntropySolution_iff ht.le e.orthonormal).mp
    (h.finite ht hσ e hk hd hF h0)
  have hb : ParticleTestingData q w e F t :=
    ⟨hq.measurable, hq.nonneg, hq.mass, hq.gradient, hq.fisher, hq.current⟩
  have hn := norm_le_sum_abs_inner_of_expansion e.orthonormal (fun v => by
    simpa only [real_inner_comm v] using (e.sum_repr' v).symm)
  have hsplit := kernelSplit_chosen hk hd
  unfold m
  constructor
  · intro φ hφ hc
    rw [hv.law le_rfl]
    exact (hb.compact_drift ht e.orthonormal hn hF hsplit hφ hc).2.1
  · filter_upwards [relativeTests_particleLaw hq.measurable hq.nonneg hq.mass e.orthonormal
      hq.fisher hq.gradient, ae_restrict_mem measurableSet_Icc] with s hs hst
    rw [hv.law hst.2]
    haveI := particleLaw_finite hq.measurable hq.nonneg
      fun u hu => hq.mass u (Icc_subset_Icc_right hst.2 hu)
    exact hsplit.divergenceLimits (fun i l hil => relative_ae_particleLaw q s i l hil)
      hs.1 hs.2.1

end JabinWang
