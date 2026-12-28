import JabinWang.ShearPlanar
import JabinWang.MultiplierExistence

/-!
# Existence in all transverse dimensions up to two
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

theorem low_potential (hm : m ≤ 1) (he : Orthonormal ℝ e) (hs : Speed g) :
    AbsolutePotential (fun x => ‖field e g x‖) := by
  let u := fun t : ℝ => ‖g (fun _ => t)‖
  have hu : Measurable u := (hs.measurable.comp (measurable_pi_lambda _ fun _ =>
    measurable_id)).norm
  have hx (x : Cell (m+1)) : transverse x = fun _ => x (Fin.last m) := by
    funext j
    have hj : j.succ = Fin.last m := by ext; simp; omega
    exact congrArg x hj
  have hi : Integrable u (volume.restrict (Ico 0 1)) := by
    apply ((torus_projection (Fin.last m)).integrable_comp hu.aestronglyMeasurable).mp
    exact ((transverse_preserving m).integrable_comp_of_integrable hs.integrable.norm).congr
      (ae_of_all _ fun x => congrArg (fun y => ‖g y‖) (hx x))
  simp_rw [norm_field he, hx]
  exact coordinate_absolutePotential hi (Fin.last m)

theorem admissible_low (hm : m ≤ 2) (hN : 0 < N) (hp : FiniteEntropyDensity (base N m) p)
    (hs : Speed g) : Admissible p g 1 1 := by
  rcases hm.eq_or_lt with rfl | hm'
  · exact admissible_planar hN hp hs.measurable hs.integrable
  let e := EuclideanSpace.basisFun (Fin (m+1)) ℝ
  have hF := hs.divergence e.orthonormal
  have ht := low_potential (by omega) e.orthonormal hs
  obtain ⟨ρ,w,h,hw⟩ := proposition1_of_absolute hN one_pos one_pos le_rfl e
    NegSobolev.zero DivergenceFreeKernel.zero.div_mem hF ht hp.nonneg hp.mass
    ((absoluteKL_formula hp.nonneg hp.mass).1.mpr hp.finite)
  exact ((spectrum zero_le_one e.orthonormal (parallel_zero m) h.toProbabilityData
    h.equation).current_iff one_pos e.orthonormal hs.measurable h.initial_law).mp hw

theorem low_solution (hm : m ≤ 2) (hN : 0 < N) (hT : 0 < T)
    (hθ : 0 < θ) (hle : θ ≤ σ) (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (ha : Parallel κ)
    (hF : BoundedDivergence (field e g) 0 e) (hp : FiniteEntropyDensity (base N m) p) :
    ∃ ρ w, Solution p ρ w e g κ θ σ T :=
  solution_of_admissible hN hT hθ hle e hk hd ha hF hp
    (admissible_low hm hN hp (speed_of_divergence e hF))

end

end Shear

end JabinWang
