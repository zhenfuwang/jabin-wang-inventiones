import JabinWang.ShearMixedSelection
import JabinWang.ShearTransverseCorrection
import JabinWang.ShearPerturbationData

/-!
# Existence and necessity with a form-bounded background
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

theorem Perturbation.approximation (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (h : Perturbation g H e f A) :
    ∃ G D, UniformFormApproximation H f e G ∧ ∀ n, TransverseField (G n) e D := by
  have hh := h.background e
  obtain ⟨V,hv⟩ := hh.correction
  obtain ⟨D,hd⟩ := correction_transverse e.orthonormal hh h.transverse hv
  exact ⟨_,D,hv.uniform hh e.orthonormal h.form,hd⟩

/-- Bounded transverse motion changes the transverse law but preserves
the initial heat criterion. The background may attain the critical form
exponent, and the longitudinal interaction may be a distribution. -/
theorem transverse_existence (hN : 0 < N) (hT : 0 < T) (hθ : 0 < θ) (hle : θ ≤ σ)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hK : TransverseKernel κ K B)
    (h : Perturbation g H e f A) (hp : FiniteEntropyDensity (base N m) p)
    (hi : Admissible p g 1 1) :
    ∃ ρ w, Theorem1Solution p ρ w e (field e g + H) f κ θ σ T ∧
      ShiftedControl p ρ T (currentCoefficient N κ f σ T) := by
  obtain ⟨G,D,ha,ht⟩ := h.approximation e
  exact mixed_selection hN hT hθ hle e hk hd hK (h.speed e) (h.background e)
    h.transverse h.form ha ht hp hi

theorem transverse_criterion (hN : 0 < N) (hT : 0 < T) (hθ : 0 < θ) (hle : θ ≤ σ)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hK : TransverseKernel κ K B)
    (h : Perturbation g H e f A) (hp : FiniteEntropyDensity (base N m) p) :
    let F := field e g + H
    ((∃ ρ w, Theorem1Solution p ρ w e F f κ θ σ T) ↔ Admissible p g 1 1) ∧
    ((∃ ρ, EntropySolution ρ e F f κ σ T ∧ ρ 0 =ᵐ[base N m] p) ↔ Admissible p g 1 1) := by
  intro F
  have hn {ρ : ℝ → State N m → ℝ} := entropy_necessary (ρ := ρ) hN hT (hθ.trans_le hle)
    e hk hd hK h.divergence (h.background e) h.transverse h.form hp
  have hs (hi : Admissible p g 1 1) : ∃ ρ w, Theorem1Solution p ρ w e F f κ θ σ T := by
    obtain ⟨ρ,w,hρ,_⟩ := transverse_existence hN hT hθ hle e hk hd hK h hp hi
    exact ⟨ρ,w,hρ⟩
  refine ⟨⟨fun ⟨ρ,w,hρ⟩ => hn ⟨w,hρ.toCompactEntropySolution⟩ hρ.initial_law,hs⟩,
    ⟨fun ⟨ρ,hρ,h₀⟩ => hn hρ h₀,?_⟩⟩
  intro hi
  obtain ⟨ρ,w,hρ⟩ := hs hi
  exact ⟨ρ,⟨w,hρ.toCompactEntropySolution⟩,hρ.initial_law⟩

end Shear

end

end JabinWang
