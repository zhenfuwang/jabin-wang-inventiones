import JabinWang.ShearTiltedChaos
import JabinWang.JointEntropyLimit

/-!
# Full convergence on the solvable side of the shear threshold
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

theorem Family.joint (h : Family p ρ w e g κ T τ) (hd : DivergenceFreeKernel κ)
    (hi : Tendsto (fun N => absoluteKL (base N m) (p N)) atTop (𝓝 0)) :
    JointEntropyConvergence ρ w τ T :=
  joint_incompressible (F := fun _ => field e g) (κ := fun _ => κ) h.time.le (fun _ _ => hd)
    (fun N hN => (h.particle N hN).toClosedEntropySolution)
    (fun N hN => (h.particle N hN).initial_law) hi

theorem initial_total (hm : 0 < m) (hb : 0 ≤ b) (hd : b < m) :
    Tendsto (fun N => absoluteKL (base N m) (initial N m b)) atTop (𝓝 0) :=
  RandomLabel.total_tendsto (bias_measurable m b) (bias_nonneg hm hb hd) (bias_finite hm hb hd)

theorem tilted_total (hm : 0 < m) (hb : 0 ≤ b) (hd : b < m) :
    Tendsto (fun N => absoluteKL (base N m) (tilted N m b)) atTop (𝓝 0) :=
  RandomLabel.total_tendsto (modulated_measurable (density_measurable m b))
    (modulated_nonneg (density_nonneg hm hb hd))
    (modulated_finite (density_measurable m b) (finite hm hb hd))

theorem tilted_distance (hm : 0 < m) (hb : 0 ≤ b) (hd : b < m) :
    Tendsto (fun N => eLpNorm (tilted N m b - fun _ => (1 : ℝ)) 1 (base N m)) atTop (𝓝 0) :=
  RandomLabel.joint (modulated_measurable (density_measurable m b))
    (modulated_nonneg (density_nonneg hm hb hd))
    (modulated_finite (density_measurable m b) (finite hm hb hd))

/-- Incompressibility allows the entire law to converge even for
viscosities tending to zero at an arbitrary rate. -/
theorem tilted_joint (hm : 2 < m) (hb : 0 ≤ b) (hd : b < m)
    (ha : 0 ≤ a) (ha' : a < m) (ht : 0 < t) (hab : a + b < (m : ℝ) + 2)
    (hT : 0 < T) (hτ : ∀ N, 0 < N → 0 < τ N)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hk : NegSobolev κ) (hdiv : DivergenceFreeKernel κ) (hp : Parallel κ) :
    ∃ ρ w, Family (fun N => tilted N m b) ρ w e (profile t a) κ T τ ∧
      JointEntropyConvergence ρ w τ T := by
  have hm' : 0 < m := by omega
  obtain ⟨ρ,w,h⟩ := (tilted_family_iff hm hb hd ha ha' ht hT hτ e hk hdiv.div_mem hp).mpr hab
  exact ⟨ρ,w,h,h.joint hdiv (tilted_total hm' hb hd)⟩

end

end Shear

end JabinWang
