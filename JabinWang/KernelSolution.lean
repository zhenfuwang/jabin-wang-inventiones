import JabinWang.KernelEquations

/-!
# Definition 2 with distributional pair interactions

The weak equations and the entropy inequality use only the original
kernel and its divergence. The two bounded potentials are introduced
in the proof of the equivalence and can then be chosen freely.
-/

namespace JabinWang
open MeasureTheory Set
open scoped RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inequality (8) at a single observation time. The off-diagonal
interaction uses the original distributional divergence. -/
def KernelDissipation (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (f : Cell d → ℝ)
    (κ : KernelDistribution d) (σN s : ℝ) : Prop :=
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  logPairing m (ρ s) (ρ s) + σN * (∑ i, ∫ z, ‖w i z‖ ^ 2 / ρ z.1 z.2
    ∂(volume.restrict (Ioc 0 s)).prod m) ≤
  logPairing m (ρ 0) (ρ 0) - (∫ z, liftSum N (fun _ => f) z ∂particleLaw m ρ s) -
    kernelParticleDivergence (particleLaw m ρ s) κ

/-- The empirical terms in (6) and (8) are limits of interactions of
distinct particles. The kernel hypotheses in Theorem 1 guarantee that
these limits exist on the time slices needed for both equations. -/
structure KernelEntropyData (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (F : Cell d → E) (f : Cell d → ℝ)
    (κ : KernelDistribution d) (σN t : ℝ) : Prop where
  measurable : Measurable (Function.uncurry ρ)
  nonneg : ∀ s x, 0 ≤ ρ s x
  mass : ∀ s ∈ Icc 0 t, (∫ x, ρ s x ∂Measure.pi fun _ => torusVolume d) = 1
  initial : Integrable (fun x => ρ 0 x * Real.log (ρ 0 x)) (Measure.pi fun _ => torusVolume d)
  entropy : ∀ᵐ s ∂volume.restrict (Icc 0 t),
    Integrable (fun x => ρ s x * Real.log (ρ s x)) (Measure.pi fun _ => torusVolume d)
  gradient : ∀ᵐ s ∂volume.restrict (Icc 0 t), JointGradient ρ w e s
  fisher : ∀ᵐ s ∂volume.restrict (Icc 0 t), FisherData ρ w s
  current : ExternalCurrent ρ F e t
  dissipation : ∀ᵐ s ∂volume.restrict (Icc 0 t), KernelDissipation ρ w f κ σN s

/-- Entropy data together with the two families of tests used by the proof. -/
structure KernelEntropySolution (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (F : Cell d → E) (f : Cell d → ℝ)
    (κ : KernelDistribution d) (σN t : ℝ) : Prop
    extends KernelEntropyData ρ w e F f κ σN t where
  joint : JointLiouvilleEquation ρ (kernelConfiguration ρ e F κ) σN t
  moving : MovingKernelEquation ρ e F κ σN t

variable {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ} {σN t : ℝ}
  {κ : KernelDistribution d} {K : ℝ}

/-- Equivalence for any one bounded decomposition of the kernel. -/
theorem kernelEntropySolution_iff (ht : 0 ≤ t) (he : Orthonormal ℝ e)
    (hk : KernelSplit κ W U K) :
    KernelEntropySolution ρ w e F f κ σN t ↔ UncenteredEntropySolution ρ w e F f W U σN t := by
  constructor
  · intro h
    have heq := hk.particle_equations (F := F) h.measurable h.nonneg h.mass he h.fisher h.gradient
    refine ⟨h.measurable, h.nonneg, h.mass, h.initial, h.entropy, h.gradient, h.fisher,
      h.current, ?_, ?_, ?_⟩
    · exact h.joint.congr_drift ht fun φ hφ => heq.mono fun _ hs => (hs.1 φ hφ).symm
    · intro T hT
      apply (h.moving T hT).congr_primitive
      filter_upwards [heq] with s hs
      dsimp only
      rw [hs.2.1 T hT]
    · filter_upwards [heq, h.dissipation] with s hs hd
      dsimp only [KernelDissipation] at hd ⊢
      rwa [hs.2.2] at hd
  · intro h
    have heq := hk.particle_equations (F := F) h.measurable h.nonneg h.mass he h.fisher h.gradient
    refine ⟨⟨h.measurable, h.nonneg, h.mass, h.initial, h.entropy, h.gradient, h.fisher,
      h.current, ?_⟩, ?_, ?_⟩
    · filter_upwards [heq, h.dissipation] with s hs hd
      dsimp only [KernelDissipation]
      rw [hs.2.2]
      exact hd
    · exact h.joint.congr_drift ht fun φ hφ => heq.mono fun _ hs => hs.1 φ hφ
    · intro T hT
      apply (h.moving T hT).congr_primitive
      filter_upwards [heq] with s hs
      dsimp only
      rw [hs.2.1 T hT]

/-- A potential representation used to state the particle equations
can be replaced by one chosen for the quantitative estimate. -/
theorem UncenteredEntropySolution.change_split
    {W' : Fin d → Fin d → Cell d → ℝ} {U' : Fin d → Cell d → ℝ} {K' : ℝ}
    (h : UncenteredEntropySolution ρ w e F f W U σN t) (ht : 0 ≤ t) (he : Orthonormal ℝ e)
    (hk : KernelSplit κ W U K) (hk' : KernelSplit κ W' U' K') :
    UncenteredEntropySolution ρ w e F f W' U' σN t :=
  (kernelEntropySolution_iff ht he hk').mp ((kernelEntropySolution_iff ht he hk).mpr h)

end JabinWang
