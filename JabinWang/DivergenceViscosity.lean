import JabinWang.DivergenceEssential
import JabinWang.InitialLaws

/-!
# Full convergence under large particle diffusivity
-/

namespace JabinWang
namespace DivergenceEstimate

open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace

noncomputable section

variable {d : ℕ} {T : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : ℕ → Cell d → E} {κ : ℕ → KernelDistribution d}
  {ρ : ∀ N, ℝ → (Fin N → Cell d) → ℝ} {w : ∀ N, Fin N → ℝ × (Fin N → Cell d) → E}
  {τ : ℕ → ℝ} {p : ∀ N, (Fin N → Cell d) → ℝ}
  {q : ∀ N, ℝ → (Fin N → Cell d) → ℝ} {f : ℕ → Cell d → ℝ}

local notation "m" => fun N : ℕ => Measure.pi (fun _ : Fin N => torusVolume d)

variable {L : KernelDistribution d} {A : Cell d → E}

/-- Any fixed admissible interaction, including a compressible one.
The rate of divergence of the viscosities is unrestricted. -/
theorem large_viscosity (he : Orthonormal ℝ e) (hk : NegSobolev L)
    (hd : NegSobolev (kernelDiv L)) (hF : BoundedDivergence A 0 e)
    (h : InitialLaws p ρ w e A 0 L T τ)
    (hi : Tendsto (fun N => absoluteKL (m N) (p N)) atTop (𝓝 0))
    (ht : Tendsto τ atTop atTop) : JointEntropyConvergence ρ w τ T := by
  refine limit (κ := fun _ => L) (F := fun _ => A) (f := fun _ => 0) h.time.le he h.positive
    (fun _ _ => hk) (fun _ _ => hd) (fun _ _ => hF)
    (fun N hn => (h.particle N hn).toClosedEntropySolution) ?_ (growth_large_viscosity L ht) ?_
  · refine hi.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hn
    exact densityKL_congr (h.particle N hn).initial_law.symm (ae_eq_refl _)
  · simp [divergenceSize]

end

end DivergenceEstimate

end JabinWang
