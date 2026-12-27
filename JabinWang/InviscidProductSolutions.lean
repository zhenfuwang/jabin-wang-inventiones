import JabinWang.ConstantParticleDrift
import JabinWang.Proposition1
import JabinWang.InitialRelative
import JabinWang.InviscidComparison

/-!
# Particle existence for both velocity classes in Theorem 2
-/

namespace JabinWang

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {d N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {T t σ τ c b : ℝ} {r u s v : ℝ → Cell d → ℝ} {κ : KernelDistribution d}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {P Q : Set ℝ}
  {ρ q : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ} {ν : ℕ → ℝ}

namespace Inviscid

variable {K : Fin d → Cell d → ℝ} {D : Cell d → ℝ}
  {A L M U G R M' U' G' : ℝ}
  {w : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell d) → E}

open scoped RealInnerProductSpace

variable {p : ℝ → (Fin N → Cell d) → ℝ}
  {W : Fin N → ℝ × (Fin N → Cell d) → E} {m : Cell d}

/-- Transfer the weak equation back from the centered interaction.
The divergence contribution and the Fisher information are unchanged. -/
theorem restore_velocity (h : FunctionEntropySolution p W e
    (fun x => F x + driftCorrection N e m) f (subtractVelocity K m) D τ T) :
    FunctionEntropySolution p W e F f K D τ T := by
  refine ⟨h.toProbabilityData,?_,h.gradient,h.measurableGradient,h.integrable,h.dissipation⟩
  let μ := particleLaw (Measure.pi fun _ => torusVolume d) p T
  haveI : IsFiniteMeasure μ := h.toProbabilityData.spacetime_finite le_rfl
  have hg (φ) (hφ : MovingConfiguration φ) (i : Fin N) :
      Integrable ((movingTest e φ).grad i) μ :=
    (hφ.grad_top (ρ := p) (s := T) e i).integrable le_top
  have hr (φ) (hφ : MovingConfiguration φ) (ht : CompactTime T φ) (i : Fin N) (j : Fin d) :=
    restore_row (k := K j) (a := m j) ((hg φ hφ i).inner_const (𝕜 := ℝ) (e j))
      (h.equation.1 φ hφ ht i j)
  refine ⟨fun φ hφ ht i j => (hr φ hφ ht i j).1,?_⟩
  intro φ hφ ht
  obtain ⟨hi,he⟩ := h.equation.2 φ hφ ht
  have ha := drift_integral e m (hg φ hφ)
  have hd : regularParticleTest e (fun x => F x + driftCorrection N e m) τ φ =
      fun z => regularParticleTest e F τ φ z +
        ∑ i, ⟪driftCorrection N e m,(movingTest e φ).grad i z⟫ := by
    funext z
    simp only [regularParticleTest,inner_add_left,Finset.sum_add_distrib,add_assoc]
  rw [hd] at hi he
  have hi' : Integrable (regularParticleTest e F τ φ) μ := by
    simpa only [add_sub_cancel_right] using hi.sub' ha.1
  refine ⟨hi',?_⟩
  have hs : functionInteraction μ K e φ = functionInteraction μ (subtractVelocity K m) e φ +
      (∫ z, ∑ i, ⟪driftCorrection N e m,(movingTest e φ).grad i z⟫ ∂μ) := by
    rw [ha.2]
    unfold functionInteraction
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (hr φ hφ ht i j).2
  rw [integral_add hi' ha.1] at he
  rw [hs,← add_assoc,add_right_comm (∫ z, regularParticleTest e F τ φ z ∂μ)]
  exact he

/-- Proposition 1 with ordinary integrals in (6) and (8), allowing the
nonzero mean of a bounded kernel. The initial law can be arbitrary. -/
theorem EssentialKernel.solution {a : (Fin N → Cell d) → ℝ}
    (h : EssentialKernel K D A L) (hd : 0 < d) (hN : 0 < N) (hT : 0 < T)
    (hτ : 0 < τ) (e : OrthonormalBasis (Fin d) ℝ E)
    (hF : BoundedDivergence F f e) (hb : MemLp F ∞ (torusVolume d))
    (hn : ∀ᵐ x ∂jointVolume N d, 0 ≤ a x) (hm : (∫ x, a x ∂jointVolume N d) = 1)
    (h0 : absoluteKL (jointVolume N d) a ≠ ∞) :
    ∃ p W, FunctionEntropySolution p W e F f K D τ T ∧
      p 0 =ᵐ[jointVolume N d] a ∧ JointLimit p p T ∧ ClosedFlow p p W e F f K D A L τ T ∧
      (ExchangeableDensity (torusVolume d) a → ∀ t ∈ Icc 0 T,
        ExchangeableDensity (torusVolume d) (p t)) := by
  obtain ⟨m,hK,hk,hD,ha,ha'⟩ := h.center hd
  let b := driftCorrection N e m
  have hF' := add_drift hF b
  have hb' : MemLp (fun x => F x + b) ∞ (torusVolume d) := hb.add (memLp_const b)
  obtain ⟨p,W,hw⟩ := proposition1 hN hT hτ le_rfl e hk hD hF' hb' hn hm h0
  have hf : absoluteKL (jointVolume N d) (p 0) ≠ ∞ :=
    (densityKL_congr hw.initial_law (ae_eq_refl _)).trans_ne h0
  have hg := (functionEntropySolution_iff_compact hT hτ e hK hk hD hF' ha ha' hf).mpr
    hw.toCompactEntropySolution
  have hu := restore_velocity hg
  obtain ⟨B,hB⟩ := hw.traces
  have hc := (WeakSolution.of_function hu A).closed hd hT hτ.le hF h hf hB
  exact ⟨p,W,hu,hw.initial_law,hw.limit,
    ⟨hB.version hu.measurable,hc,B,hB⟩,hw.symmetric⟩

end Inviscid

end JabinWang
