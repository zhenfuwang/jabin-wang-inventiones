import JabinWang.MovingRelative

/-!
# Disintegration and regularization for general joint tests

For each smooth joint test, the convolution limit of the pair actions
exists on the whole space-time law up to a good endpoint. It yields the
integral of the instantaneous drift. No exchange of limits and integrals
is assumed.
-/

namespace JabinWang
open MeasureTheory Set Filter Finset
open scoped Topology RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {F : Cell d → E} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ} {s t K : ℝ}
  {μ : Measure (ℝ × (Fin N → Cell d))} {T : TestData (Fin N → Cell d) E N}
  {u : Fin N → ℝ × (Fin N → Cell d) → E} {φ : ℝ × (Fin N → Cell d) → ℝ}

/-- Each individual action in the integrated drift is a genuine limit. -/
def PairLimits (μ : Measure (ℝ × (Fin N → Cell d))) (κ : KernelDistribution d)
    (e : Fin d → E) (T : TestData (Fin N → Cell d) E N) : Prop :=
  ∀ i j, let b := fun z => ⟪T.grad i z, e j⟫
    Tendsto (fun n => pairRow μ i b (regularizedAction κ j n)) atTop (𝓝 (particleAction μ κ j i b))

theorem RelativeTestData.limits [IsFiniteMeasure μ] (h : RelativeTestData μ u e T)
    (hk : KernelSplit κ W U K) (ha : RelativeAC μ) : PairLimits μ κ e T := by
  intro i a b
  let H := weightedTestDerivative e u T.grad ((torusTests N e).hessian T)
  have ht := hk.tendsto_particleAction (H := fun j => H i (finProdFinEquiv (a, j))) ha a i
    (((h.1 i).inner_const (𝕜 := ℝ) (e a)).integrable le_top) (fun _ => h.2.1 i _) (by
      intro l hil j
      simpa only [Equiv.symm_apply_apply] using h.2.2 i l hil (finProdFinEquiv (a, j)))
  unfold particleAction
  rw [ht.limUnder_eq]
  exact ht

theorem MovingConfiguration.drift_time (h : MovingConfiguration φ) (he : Orthonormal ℝ e)
    (hm : Measurable (Function.uncurry ρ)) (hp : ∀ s x, 0 ≤ ρ s x)
    (hmass : ∀ s ∈ Icc 0 t, (∫ x, ρ s x ∂Measure.pi fun _ => torusVolume d) = 1)
    (hf : ∀ᵐ s ∂volume.restrict (Icc 0 t), FisherData ρ w s)
    (hg : ∀ᵐ s ∂volume.restrict (Icc 0 t), JointGradient ρ w e s)
    (hk : KernelSplit κ W U K) (hs : s ∈ Icc 0 t)
    (hF : ∀ i : Fin N, Integrable (fun z => F (z.2 i))
      (particleLaw (Measure.pi fun _ => torusVolume d) ρ s))
    (hu : ∀ i, MemLp (densityScore ρ w i) 2 (particleLaw (Measure.pi fun _ => torusVolume d) ρ s)) :
    let μ := particleLaw (Measure.pi fun _ => torusVolume d) ρ s
    let B := fun q => kernelConfiguration ρ e F κ (fun x => φ (q, x)) q
    PairLimits μ κ e (movingTest e φ) ∧ IntervalIntegrable B volume 0 s ∧
      kernelParticleDrift μ F κ e (movingTest e φ) = ∫ q in (0 : ℝ)..s, B q := by
  intro μ B
  let T := movingTest e φ
  haveI : IsFiniteMeasure μ := particleLaw_finite hm hp fun q hq =>
    hmass q (Icc_subset_Icc_right hs.2 hq)
  have ha : RelativeAC μ := fun i l hil => relative_ae_particleLaw ρ s i l hil
  have hT := h.relative he hm hp hmass hf hg hs hu
  have heq : (fun q => uncenteredDrift (particleSlice ρ q) F W U e (densityScore ρ w) T)
      =ᵐ[volume.restrict (uIoc 0 s)] B := by
    rw [uIoc_of_le hs.1, restrict_Ioc_eq_restrict_Icc]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs.2)
      (relativeTests_particleSlice hm hp hmass he hf hg),
      ae_restrict_mem measurableSet_Icc] with q hq ht
    haveI := particleSlice_finite (hp q) (hmass q (Icc_subset_Icc_right hs.2 ht))
    have hb : RelativeAC (particleSlice ρ q) := fun i l hil => relative_ae_particleSlice ρ q i l hil
    have hd := h.relativeSlice he fun ψ hψ => hq _ (.inl ⟨ψ, hψ, rfl⟩)
    exact (hk.drift_eq hb hd.1 hd.2.1 hd.2.2).symm.trans
      (kernelParticleDrift_congr ρ q (T := T) (S := configurationTest e (fun x => φ (q, x)))
        (fun _ _ => rfl))
  refine ⟨hT.limits hk ha,
    (intervalIntegrable_uncenteredDrift hm hp hk hs.1 hF hT).congr_ae heq, ?_⟩
  rw [hk.drift_eq ha hT.1 hT.2.1 hT.2.2, uncenteredDrift_slices hm hp hk hs.1 hF hT]
  exact intervalIntegral.integral_congr_ae_restrict heq

end JabinWang
