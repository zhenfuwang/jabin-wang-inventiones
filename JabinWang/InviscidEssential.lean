import JabinWang.EssentialKernel

/-!
# Particle data before choosing kernel representatives

In the odd case one may use the full Delort equation even if the
velocity is odd only almost everywhere. The normalization preserves
both possible forms of the compact equation and the same weak gradient.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set Finset
open scoped RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {e : Fin d → E} {F : Cell d → E}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {f D H : Cell d → ℝ}
  {K J : Fin d → Cell d → ℝ} {τ t A L : ℝ}

private theorem pair_congr {μ : Measure (ℝ × (Fin N → Cell d))}
    (ha : RelativeAC μ) {i : Fin N} {b : ℝ × (Fin N → Cell d) → ℝ}
    {k g : Cell d → ℝ} (h : k =ᵐ[volume] g) (hi : PairIntegrable μ i b k) :
    PairIntegrable μ i b g := by
  intro l hil
  have hv := ha i l hil (p := fun x => k x = g x) h
  refine (hi l hil).congr ?_
  filter_upwards [hv] with z hz
  exact congrArg (b z * ·) hz

theorem functionEquation_congr (hp : FunctionParticleEquation ρ e F K τ t)
    (he : Orthonormal ℝ e) (h : ∀ j, K j =ᵐ[volume] J j) :
    FunctionParticleEquation ρ e F J τ t := by
  let μ := particleLaw (jointVolume N d) ρ t
  have ha : RelativeAC μ := fun i l hil => relative_ae_particleLaw ρ t i l hil
  have hi : FunctionInteractionIntegrable μ J e t :=
    fun φ hφ hc i j => pair_congr ha (h j) (hp.1 φ hφ hc i j)
  refine ⟨hi, fun φ hφ hc => ?_⟩
  have hb : functionInteraction μ K e φ = functionInteraction μ J e φ :=
    (jointDrift_integral he (hp.1 φ hφ hc)).2.symm.trans
      ((integral_congr_ae (jointDrift_congr ha h φ)).trans (jointDrift_integral he (hi φ hφ hc)).2)
  rw [← hb]
  exact hp.2 φ hφ hc

structure WeakSolution (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (F : Cell d → E) (f : Cell d → ℝ) (K : Fin d → Cell d → ℝ)
    (D : Cell d → ℝ) (A τ t : ℝ) : Prop extends EnergyPath ρ w f D τ t where
  equation : FunctionParticleEquation ρ e F K τ t ∨
    (EssentialOdd K A ∧ DelortEquation ρ e F K τ t)
  gradient : DiffusiveGradient ρ w e τ t

theorem WeakSolution.of_function (h : FunctionEntropySolution ρ w e F f K D τ t) (A : ℝ) :
    WeakSolution ρ w e F f K D A τ t :=
  ⟨⟨h.toProbabilityData, h.dissipation⟩, Or.inl h.equation,
    fun _ => ⟨h.gradient, h.measurableGradient⟩⟩

theorem WeakSolution.of_delort (h : DelortSolution ρ w e F f K D τ t)
    (ho : EssentialOdd K A) : WeakSolution ρ w e F f K D A τ t :=
  ⟨h.toEnergyPath, Or.inr ⟨ho, h.equation⟩, h.gradient⟩

theorem WeakSolution.normalize (h : WeakSolution ρ w e F f K D A τ t)
    (he : Orthonormal ℝ e) (hk : NormalizedKernel K J D H A L) :
    Solution ρ w e F f J H τ t := by
  refine ⟨h.toEnergyPath.congr_div hk.agree_div, ?_, h.gradient⟩
  rcases h.equation with ha|⟨ho, hd⟩
  · exact Or.inl (functionEquation_congr ha he hk.agree)
  · exact Or.inr ⟨A, hk.odd ho, hd.congr_kernel hk.agree⟩

end JabinWang.Inviscid
