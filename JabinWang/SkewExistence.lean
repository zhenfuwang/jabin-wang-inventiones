import JabinWang.SkewEvolution
import JabinWang.SkewParticle
import JabinWang.ExistenceEquation
import JabinWang.ExistenceDistribution

/-!
# Entropy solutions with an additional distributional drift
-/

namespace JabinWang

open MeasureTheory Filter Existence Finset
open Set (Icc Ioo Ioc Ico)
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Skew

variable {N d : ℕ} {T s τ σ : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Potential d} {L : System d E} {P : Initial N d} {v : Population N d T}
    {φ ψ : SpaceTime N d → ℝ}

namespace Potential

variable (A : Potential d) (L : System d E)

theorem entry_integrable (v : Population N d T) (hφ : MovingConfiguration φ)
    (i : Fin N) (j : Fin d) :
    Integrable (entry A (L.vector v) L.e φ i j) (region N d T) := by
  unfold entry
  simp only [L.coordinate]
  exact (v.current (i,j)).mul_of_top_left (rotated_top A T hφ i j)

theorem variation_integral (v : Population N d T) (hφ : MovingConfiguration φ) :
    (∫ z, A.variation φ v z ∂region N d T) = current A (L.vector v) L.e φ T := by
  have hi (i : Fin N) (j : Fin d) (_ : j ∈ univ) :
      Integrable (fun z => v.w (i,j) z * rotated A φ i j z) (region N d T) :=
    (v.current (i,j)).mul_of_top_left (rotated_top A T hφ i j)
  simp only [variation, current, entry, L.coordinate]
  rw [integral_finset_sum univ fun i _ => integrable_finset_sum univ (hi i)]
  exact sum_congr rfl fun i _ => integral_finset_sum univ (hi i)

end Potential

theorem Evolution.compact_equation (h : Evolution A L P T v) :
    ParticleEquation A (density P v) (L.vector v) L.e L.F L.κ L.σ T := by
  dsimp only [ParticleEquation]
  intro φ hφ hc
  rw [density_law P v T, density_initial]
  refine ⟨(L.regular_law h.finite h.gradient hφ).1,A.entry_integrable L v hφ,?_⟩
  rw [← L.generator_integral h.finite h.gradient hφ, ← A.variation_integral L v hφ,
    add_comm, ← add_assoc]
  exact h.equation ⟨φ,hφ,hc.terminal⟩

theorem Evolution.solution (h : Evolution A L P T v) :
    Solution A (density P v) (L.vector v) L.e L.F L.f L.κ L.σ T :=
  ⟨h.toEstimates.probability,h.compact_equation,L.distribution_gradient P h.gradient,
    ae_of_all _ fun _ i => (L.vector_measurable v i).aestronglyMeasurable,
    h.toEstimates.dissipation⟩

/-- No regularization of the skew potential or the interaction kernel
is required. A measurable initial law is attained pointwise at time zero. -/
theorem exists_solution_of_multiplier (A : Potential d)
    {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
    (hT : 0 ≤ T) (hτ : 0 < τ) (he : Orthonormal ℝ e)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (hb : FieldMultiplier F e) (P : Initial N d) :
    ∃ (ρ : ℝ → Config N d → ℝ) (w : Fin N → SpaceTime N d → E),
      ρ 0 = P.p ∧ Solution A ρ w e F f κ τ T ∧
      (ExchangeableDensity (torusVolume d) P.p → ExchangeableOn ρ T) := by
  obtain ⟨W,U,hs⟩ := kernel_decomposition hk hd
  let L : System d E := ⟨τ,hτ,e,he,F,f,hb,hF,κ,W,U,_,hs⟩
  obtain ⟨v,hv,hi⟩ := A.exists_evolution L P hT
  exact ⟨density P v,L.vector v,density_initial P v,hv.solution,hi⟩

end Skew

end

end JabinWang
