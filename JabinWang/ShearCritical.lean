import JabinWang.ShearInverseSquare
import JabinWang.ShearEquivalence

/-!
# Universal solvability for speeds controlled by the inverse square
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Waves Concentration
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

variable {δ s t : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {g : Cell m → ℝ}

variable {κ : KernelDistribution (m+1)} {η : ℝ → ℝ} {u : Cell m → ℝ}
  {ρ : ℝ → State N m → ℝ}

variable {p : State N m → ℝ} {w : Fin N → Slab N m → E}

variable {θ : ℝ} {c : Cell m}

theorem admissible_critical (hm : 2 < m) (hN : 0 < N)
    (hp : FiniteEntropyDensity (base N m) p) (hg : Measurable g)
    (hu : Controlled g a) (ha : a ≤ 2) : Admissible p g 1 1 := by
  let e := EuclideanSpace.basisFun (Fin (m+1)) ℝ
  obtain ⟨ρ,w,h⟩ := free_particle hN e hp
  have hc := critical_occupation hm e.orthonormal (parallel_zero m) h hp zero_le_one one_pos
  exact admissible_of_occupation zero_le_one one_pos e.orthonormal (parallel_zero m)
    h hg hu (hc.mono (by omega) ha)

/-- Every finite-entropy joint law works, including laws with no
additional positive power moment at the pole. -/
theorem critical_solution (hm : 2 < m) (hN : 0 < N) (hT : 0 < T)
    (hθ : 0 < θ) (hle : θ ≤ σ) (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (ha : Parallel κ)
    (hF : BoundedDivergence (field e g) 0 e) (hp : FiniteEntropyDensity (base N m) p)
    (hu : Controlled g a) (hb : a ≤ 2) :
    ∃ ρ w, Solution p ρ w e g κ θ σ T := by
  apply solution_of_admissible hN hT hθ hle e hk hd ha hF hp
  exact admissible_critical hm hN hp (speed_of_divergence e hF).measurable hu hb

end

end Shear

end JabinWang
