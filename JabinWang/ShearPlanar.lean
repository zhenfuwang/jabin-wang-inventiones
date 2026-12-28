import JabinWang.ShearBallDensity
import JabinWang.ShearCritical

/-!
# Universal existence for shears with two transverse coordinates
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Waves Concentration
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

variable {N : ℕ} {a b r T σ : ℝ}

variable {δ s t : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin 3 → E} {g : Cell 2 → ℝ}

variable {κ : KernelDistribution 3} {η : ℝ → ℝ} {u : Cell 2 → ℝ}
  {ρ : ℝ → State N 2 → ℝ}

variable {p : State N 2 → ℝ} {w : Fin N → Slab N 2 → E}

variable {θ : ℝ} {c : Cell 2}

/-- In two transverse dimensions the whole occupation measure has
a bounded density. The bound is independent of the shear speed. -/
theorem planar_visit (he : Orthonormal ℝ e) (hk : Parallel (m := 2) κ) {f : Cell 3 → ℝ}
    (h : Proposition1Solution p ρ w e (field e g) f κ θ σ T)
    (hp : FiniteEntropyDensity (base N 2) p) (hT : 0 ≤ T) (hσ : 0 < σ) (i : Fin N) :
    visit ρ T i ≤ ENNReal.ofReal (ballFactor 2 * occupationCost p σ T / 4) • torusVolume 2 := by
  haveI := particleLaw_finite (ν := torusVolume 3) h.measurable h.nonneg h.mass
  haveI : IsFiniteMeasure (visit ρ T i) := by unfold visit; infer_instance
  exact planar_bound (visit_ac ρ T i) fun x _ hr =>
    visit_ball (by decide) he hk h hp hT hσ i x hr

theorem admissible_planar (hN : 0 < N) (hp : FiniteEntropyDensity (base N 2) p)
    (hg : Measurable g) (hi : Integrable g (torusVolume 2)) : Admissible p g 1 1 := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  obtain ⟨ρ,w,h⟩ := free_particle hN e hp
  have hs := spectrum zero_le_one e.orthonormal (parallel_zero 2) h.toProbabilityData h.equation
  apply (hs.current_iff one_pos e.orthonormal hg h.initial_law).mp
  rw [visit_current ρ 1 e.orthonormal hg]
  exact fun i => (hi.smul_measure ENNReal.ofReal_ne_top).mono_measure
    (planar_visit e.orthonormal (parallel_zero 2) h hp zero_le_one one_pos i)

/-- The bounded-divergence hypothesis already supplies the requisite
integrability of the speed on the transverse torus. -/
theorem planar_solution (hN : 0 < N) (hT : 0 < T) (hθ : 0 < θ) (hle : θ ≤ σ)
    (e : OrthonormalBasis (Fin 3) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (ha : Parallel (m := 2) κ)
    (hF : BoundedDivergence (field e g) 0 e) (hp : FiniteEntropyDensity (base N 2) p) :
    ∃ ρ w, Solution p ρ w e g κ θ σ T := by
  have hs := speed_of_divergence e hF
  exact solution_of_admissible hN hT hθ hle e hk hd ha hF hp
    (admissible_planar hN hp hs.measurable hs.integrable)

end

end Shear

end JabinWang
