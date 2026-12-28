import JabinWang.ShearEquivalence
import JabinWang.Noninteracting

/-!
# The two-power moment criterion for arbitrary joint initial densities
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {T σ θ : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {g : Cell m → ℝ}
  {κ : KernelDistribution (m+1)}
  {p : State N m → ℝ} {ρ : ℝ → State N m → ℝ} {w : Fin N → Slab N m → E}

variable {a : ℝ}

theorem free_particle (hN : 0 < N) (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hp : FiniteEntropyDensity (base N m) p) :
    ∃ ρ w, Proposition1Solution p ρ w e (field e 0) 0 0 1 1 1 := by
  have hg : Speed (0 : Cell m → ℝ) :=
    ⟨measurable_const,fun _ _ => rfl,integrable_zero _ _ _⟩
  have hb : MemLp (field e 0) ∞ (torusVolume (m+1)) := by
    rw [show field e 0 = 0 by funext x; simp [field]]
    exact MemLp.zero
  exact proposition1 hN one_pos one_pos le_rfl e NegSobolev.zero
    DivergenceFreeKernel.zero.div_mem (hg.divergence e.orthonormal) hb hp.nonneg hp.mass
      ((absoluteKL_formula hp.nonneg hp.mass).1.mpr hp.finite)

theorem admissible_of_occupation (hT : 0 ≤ T) (hσ : 0 < σ)
    (he : Orthonormal ℝ e) (ha : Parallel κ)
    {g' : Cell m → ℝ} (h : Proposition1Solution p ρ w e (field e g') 0 κ θ σ T)
    (hg : Measurable g) (hu : Controlled g a) (hi : Occupation ρ T a) :
    Admissible p g σ T := by
  haveI := particleLaw_finite (ν := torusVolume (m+1)) h.measurable h.nonneg h.mass
  have hs := spectrum hT he ha h.toProbabilityData h.equation
  exact (hs.current_iff hσ he hg h.initial_law).mp (hi.current he hg hu)

theorem admissible_of_moment (hN : 0 < N) (hp : FiniteEntropyDensity (base N m) p)
    (hg : Measurable g) (hu : Controlled g a) (ha : 2 < a) (hm : a < m)
    (hi : InitialMoment p (a - 2)) : Admissible p g 1 1 := by
  let e := EuclideanSpace.basisFun (Fin (m+1)) ℝ
  obtain ⟨ρ,w,h⟩ := free_particle hN e hp
  have hc := occupation e.orthonormal (parallel_zero m) h zero_le_one one_pos ha hm hi
  exact admissible_of_occupation zero_le_one one_pos e.orthonormal (parallel_zero m)
    h hg hu hc

/-- For comparable powers, the initial heat condition is exactly a
moment of order two less. No conditional independence is needed. -/
theorem admissible_moment_iff (hN : 0 < N) (hp : FiniteEntropyDensity (base N m) p)
    (hg : Speed g) (hu : Controlled g a) (hl : Dominates g a)
    (ha : 2 < a) (hm : a < m) :
    Admissible p g 1 1 ↔ InitialMoment p (a - 2) := by
  refine ⟨fun hi => ?_,admissible_of_moment hN hp hg.measurable hu ha hm⟩
  let e := EuclideanSpace.basisFun (Fin (m+1)) ℝ
  obtain ⟨ρ,w,h⟩ := solution_of_admissible hN one_pos one_pos le_rfl e NegSobolev.zero
    DivergenceFreeKernel.zero.div_mem (parallel_zero m) (hg.divergence e.orthonormal) hp hi
  exact (moment_of_equation ha hm.le one_pos e (parallel_zero m) hg.measurable hl
    h.toProbabilityData h.equation).congr h.initial_law

end

end Shear

end JabinWang
