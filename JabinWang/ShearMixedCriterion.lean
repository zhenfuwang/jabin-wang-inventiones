import JabinWang.ShearMixedExistence
import JabinWang.ShearFormSolution

/-!
# Sharp heat criteria and universal low-dimensional existence
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Concentration EnergyTest
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear

open Green

variable {m N : ℕ} {T σ θ s t A B C D : ℝ} {g u : Cell m → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {F H : Cell (m+1) → E} {f : Cell (m+1) → ℝ}
  {κ τ : KernelDistribution (m+1)} {K : Fin m → Cell (m+1) → ℝ}
  {p : State N m → ℝ} {ρ : ℝ → State N m → ℝ} {w : Fin N → Slab N m → E}
  {η : ℝ → ℝ} {μ : Measure (Slab N m)}

variable {V : Fin (m+1) → Cell (m+1) → ℝ} {G : ℕ → Cell (m+1) → E}

theorem transverse_probability_iff (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hK : TransverseKernel κ K B)
    (h : Perturbation g H e f A) (hb : MemLp H ⊤ (torusVolume (m+1)))
    (hp : FiniteEntropyDensity (base N m) p) :
    (∃ ρ, ProbabilityData ρ T ∧ CompactParticleEquation ρ e (field e g + H) κ σ T ∧
      ρ 0 =ᵐ[base N m] p) ↔ Admissible p g 1 1 := by
  have hg := h.speed e
  constructor
  · rintro ⟨ρ,hq,he,h₀⟩
    exact transverse_necessary_top hσ hT e hK hg.measurable hg.integrable
      (h.background e).measurable hb hp hq he h₀
  intro hi
  obtain ⟨ρ,w,hρ,_⟩ := transverse_existence hN hT hσ le_rfl e hk hd hK h hp hi
  exact ⟨ρ,hρ.toProbabilityData,hρ.equation,hρ.initial_law⟩

/-- In ambient dimension at most three no further assumption on the
size or integrability exponent of the shear is needed. -/
theorem transverse_low (hm : m ≤ 2) (hN : 0 < N) (hT : 0 < T) (hθ : 0 < θ) (hle : θ ≤ σ)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hK : TransverseKernel κ K B)
    (h : Perturbation g H e f A) (hp : FiniteEntropyDensity (base N m) p) :
    ∃ ρ w, Theorem1Solution p ρ w e (field e g + H) f κ θ σ T ∧
      ShiftedControl p ρ T (currentCoefficient N κ f σ T) :=
  transverse_existence hN hT hθ hle e hk hd hK h hp (admissible_low hm hN hp (h.speed e))

/-- The critical exponent is measured in the transverse dimension. -/
theorem transverse_weak {q : ℝ} (hq : (m:ℝ)/2 ≤ q)
    (hN : 0 < N) (hT : 0 < T) (hθ : 0 < θ) (hle : θ ≤ σ)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hK : TransverseKernel κ K B)
    (h : Perturbation g H e f A) (hp : FiniteEntropyDensity (base N m) p)
    (hb : WeakTail (torusVolume m) q g C) :
    ∃ ρ w, Theorem1Solution p ρ w e (field e g + H) f κ θ σ T ∧
      ShiftedControl p ρ T (currentCoefficient N κ f σ T) := by
  rcases le_or_gt m 2 with hm|hm
  · exact transverse_low hm hN hT hθ hle e hk hd hK h hp
  exact transverse_existence hN hT hθ hle e hk hd hK h hp
    (admissible_form hN hp (h.speed e) ((hb.lower (by positivity) hq).formMultiplier hm))

end Shear

end

end JabinWang
