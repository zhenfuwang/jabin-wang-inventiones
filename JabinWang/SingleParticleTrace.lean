import JabinWang.SingleParticleBalance
import JabinWang.MultiplierExistence

/-!
# Closed-time tests without regularity of the scalar density
-/

namespace JabinWang

open MeasureTheory Set Filter Inviscid
open scoped ENNReal Topology ContDiff RealInnerProductSpace

namespace SingleParticle

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {κ : KernelDistribution d} {F : Cell d → E} {f g : Cell d → ℝ}
  {ρ : ℝ → (Fin 1 → Cell d) → ℝ} {φ : ℝ × Cell d → ℝ}
  {σ T s : ℝ} {w : Fin 1 → ℝ × (Fin 1 → Cell d) → E}

/-- Transfer the terminal observation as well as both integrals in (2).
The joint solution supplies the current without a prior bound on F. -/
theorem terminal (hp : ProbabilityData ρ T) (hT : 0 ≤ T)
    (hc : ParticleCurrent ρ F T) (he : Orthonormal ℝ e)
    (h : ParticleEquationAt ρ ρ e F κ σ T) (hφ : Test φ) :
    let r := density ρ
    let y := fun s => ∫ x, r s x * deriv (fun q => φ (q,x)) s ∂torusVolume d
    let v := fun s => cellFluxAction (r s) (torusVelocity 0 F r e s) σ (fun x => φ (s,x))
    IntervalIntegrable y volume 0 T ∧ IntervalIntegrable v volume 0 T ∧
      (∫ s in (0 : ℝ)..T, y s) + (∫ s in (0 : ℝ)..T, v s) +
        (∫ x, r 0 x * φ (0,x) ∂torusVolume d) = ∫ x, r T x * φ (T,x) ∂torusVolume d := by
  obtain ⟨_,hi,hq⟩ := h _ (hφ.moving 1)
  obtain ⟨hy,hv,heq⟩ := test_integral hp hT hc hφ he hi
  rw [interaction,add_zero,heq,integral (fun x => ρ 0 x * movingSum 1 φ (0,x)),
    integral (fun x => ρ T x * movingSum 1 φ (T,x))] at hq
  simp only [movingSum,Fin.sum_univ_one,embed] at hq
  exact ⟨hy,hv,hq⟩

theorem flux_at (hp : ProbabilityData ρ T) (hs : s ∈ Icc 0 T)
    (hc : ParticleCurrent ρ F T) (he : Orthonormal ℝ e)
    (h : ParticleEquationAt ρ ρ e F κ σ s) :
    SpaceTimeFluxEquation 0 F (density ρ) e σ s := by
  have hp' : ProbabilityData ρ s := ⟨hp.measurable,hp.initial,
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs.2) hp.probability⟩
  have hc' : ParticleCurrent ρ F s := by
    intro i
    rw [← particleLaw_restrict_time hs.2]
    exact (hc i).restrict
  intro φ hφ hu ht
  have hq := (terminal hp' hs.1 hc' he h (φ := φ) ⟨hφ,hu⟩).2.2
  simp only [ht, mul_zero, integral_zero] at hq
  exact eq_neg_of_add_eq_zero_left ((add_right_comm _ _ _).trans hq)

/-- The density has the exact one-site law and trace at every time. -/
structure ScalarSolution (g : Cell d → ℝ) (r : ℝ → Cell d → ℝ)
    (e : Fin d → E) (F : Cell d → E) (σ T : ℝ) : Prop where
  measurable : Measurable (Function.uncurry r)
  nonneg : ∀ s x, 0 ≤ r s x
  mass : ∀ s ∈ Icc 0 T, (∫ x, r s x ∂torusVolume d) = 1
  initial : r 0 =ᵐ[torusVolume d] g
  equation : ∀ s ∈ Icc 0 T, SpaceTimeFluxEquation 0 F r e σ s

theorem of_solution {θ : ℝ} (e : OrthonormalBasis (Fin d) ℝ E)
    (hT : 0 ≤ T) (hF : StronglyMeasurable F)
    (h : Proposition1Solution (fun x => g (x 0)) ρ w e F f κ θ σ T) :
    ScalarSolution g (density ρ) e F σ T :=
  ⟨measurable h.measurable,fun s x => h.nonneg s (embed x),fun _ hs => mass (h.mass _ hs),
    initial h.initial_law,fun s hs => flux_at h.toProbabilityData hs (h.current e hF hT)
      e.orthonormal (h.equation_at s hs)⟩

end SingleParticle

end JabinWang
