import JabinWang.ShearTransverseCurrent
import JabinWang.ShearTransportHeat

/-!
# The necessary initial heat condition with transverse drift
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

theorem transverse_current_iff (he : Orthonormal ℝ e)
    (hH : TransverseField H e A) (hk : TransverseKernel κ K B)
    (hp : FiniteEntropyDensity (base N m) p)
    (hq : ProbabilityData ρ T) (h : CompactParticleEquation ρ e (field e g + H) κ σ T)
    (h₀ : ρ 0 =ᵐ[base N m] p) (hσ : 0 < σ) (hT : 0 < T)
    (hg : Measurable g) (hi : Integrable g (torusVolume m))
    (hc : ParticleCurrent ρ H T) :
    ParticleCurrent ρ (field e g + H) T ↔ Admissible p g 1 1 := by
  rw [shear_current_iff hc,visit_current _ _ he hg]
  exact transport_iff he (hH.add_shear he g) hk hp hq h h₀ hσ hT hi

theorem transverse_necessary (hσ : 0 < σ) (hT : 0 < T)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E) (hH : TransverseField H e A)
    (hk : TransverseKernel κ K B) (hg : Measurable g) (hi : Integrable g (torusVolume m))
    (hh : StronglyMeasurable H) (hc : ParticleCurrent ρ H T)
    (hp : FiniteEntropyDensity (base N m) p)
    (hq : ProbabilityData ρ T) (h : CompactParticleEquation ρ e (field e g + H) κ σ T)
    (h₀ : ρ 0 =ᵐ[base N m] p) : Admissible p g 1 1 :=
  (transverse_current_iff e.orthonormal hH hk hp hq h h₀ hσ hT hg hi hc).mp
    (transverse_current hT hσ e hH hk hg hi hh hc hq h)

/-- Necessity for the weakest probability formulation of the
Liouville equation, including nonparallel interactions. -/
theorem transverse_necessary_top (hσ : 0 < σ) (hT : 0 < T)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hk : TransverseKernel κ K B) (hg : Measurable g) (hi : Integrable g (torusVolume m))
    (hh : StronglyMeasurable H) (hb : MemLp H ∞ (torusVolume (m+1)))
    (hp : FiniteEntropyDensity (base N m) p)
    (hq : ProbabilityData ρ T) (h : CompactParticleEquation ρ e (field e g + H) κ σ T)
    (h₀ : ρ 0 =ᵐ[base N m] p) : Admissible p g 1 1 := by
  obtain ⟨A,hH,ha⟩ := TransverseField.of_top e.orthonormal hb
  exact transverse_necessary hσ hT e hH hk hg hi hh (bounded_current hq hh ha) hp hq h h₀

end Shear

end

end JabinWang
