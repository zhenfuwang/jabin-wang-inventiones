import JabinWang.ShearJointEntropy
import JabinWang.DivergenceViscosity

/-!
# Joint convergence for compressible parallel interactions
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable section

variable {m N : ℕ} {T σ c B C : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {g : Cell m → ℝ} {κ : KernelDistribution (m+1)}
  {p : ∀ N, State N m → ℝ} {ρ : ∀ N, ℝ → State N m → ℝ}
  {w : ∀ N, Fin N → Slab N m → E}
  {r v : ℝ → Cell (m+1) → ℝ} {τ : ℕ → ℝ}


variable {a b t : ℝ}

/-- For any growth to infinity of the particle diffusivity, the whole
family approaches the uniform product throughout the solvable range. -/
theorem tilted_large_viscosity (hm : 2 < m) (hb : 0 ≤ b) (hd : b < m)
    (ha : 0 ≤ a) (ha' : a < m) (ht : 0 < t) (hab : a + b < (m : ℝ) + 2)
    (hT : 0 < T) (hτ : ∀ N, 0 < N → 0 < τ N) (hlim : Tendsto τ atTop atTop)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hk : NegSobolev κ) (hdiv : NegSobolev (kernelDiv κ)) (hp : Parallel κ) :
    ∃ ρ w, Family (fun N => tilted N m b) ρ w e (profile t a) κ T τ ∧
      JointEntropyConvergence ρ w τ T := by
  have hm' : 0 < m := by omega
  obtain ⟨ρ,w,h⟩ := (tilted_family_iff hm hb hd ha ha' ht hT hτ e hk hdiv hp).mpr hab
  exact ⟨ρ,w,h,DivergenceEstimate.large_viscosity e.orthonormal hk hdiv
    (profile_divergence hm' ha' e.orthonormal t) h.laws (tilted_total hm' hb hd) hlim⟩

end

end Shear

end JabinWang
