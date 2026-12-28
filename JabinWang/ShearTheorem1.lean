import JabinWang.ShearSharp
import JabinWang.IncompressibleChaos
import JabinWang.Noninteracting

/-!
# Theorem 1 and the sharp power threshold directly from initial data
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

open PeriodicFlow

variable {e₀ : OrthonormalBasis (Fin (m+1)) ℝ E} {θ : ℝ}

/-- The same criterion applies to weak and entropy solutions. In
particular there is no intermediate range of powers for which
probability solutions exist but entropy solutions do not. -/
theorem existence_iff (hN : 0 < N) (hm : 2 < m) (hb : 0 ≤ b) (hd : b < m)
    (ha : 0 ≤ a) (ha' : a < m) (ht : 0 < t) (hT : 0 < T) (hσ : 0 < σ)
    (e₀ : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hk : NegSobolev κ) (hdiv : DivergenceFreeKernel κ) (hp : Parallel κ) :
    let F := field e₀ (profile t a)
    let p := initial N m b
    ((∃ μ, EntropySolution μ e₀ F 0 κ σ T ∧ μ 0 =ᵐ[base N m] p) ↔ a + b < (m:ℝ) + 2) ∧
    ((∃ μ, ProbabilityData μ T ∧ CompactParticleEquation μ e₀ F κ σ T ∧
      μ 0 =ᵐ[base N m] p) ↔ a + b < (m:ℝ) + 2) ∧
    (NoFlow e₀ F κ p ↔ (m:ℝ) + 2 ≤ a + b) := by
  obtain ⟨ρ,w,h⟩ := initial_heat_flow hN (by omega : 0 < m) hb hd hT hσ le_rfl e₀
  exact (sharp hm hb hd h ha ha' ht hk hdiv hp).2

/-- Construct the trajectory before choosing the shear or the parallel
interaction. The interval entropy supremum is attained at time zero,
and the marginal estimate has no growth in the time horizon. -/
theorem theorem1 (hN : 0 < N) (hm : 2 < m) (hb : 0 ≤ b) (hd : b < m)
    (hT : 0 < T) (hθ : 0 < θ) (hle : θ ≤ σ)
    (e₀ : OrthonormalBasis (Fin (m+1)) ℝ E) :
    let p := initial N m b
    let H := absoluteKL (base N m) p / N
    ∃ ρ w, HeatFlow p ρ w e₀ θ σ T ∧
      intervalKL ρ (fun _ _ => 1) T = H ∧
      H ≤ absoluteKL (torusVolume (m+1)) (bias b) / N ∧
      (∀ l : ℕ, 0 < l → intervalMarginalError l ρ (fun _ _ => 1) T ≤ (2*l*H) ^ (1/2 : ℝ)) ∧
      ∀ a : ℝ, a < m → a + b < (m:ℝ) + 2 → ∀ t : ℝ,
        ParticleCurrent ρ (field e₀ (profile t a)) T ∧
        ∀ κ, NegSobolev κ → DivergenceFreeKernel κ → Parallel κ →
          Realizes p ρ w e₀ (profile t a) κ θ σ T := by
  intro p H
  have h₀ : 0 < m := by omega
  obtain ⟨ρ,w,h⟩ := initial_heat_flow hN h₀ hb hd hT hθ hle e₀
  have hz := divergence (g := 0) e₀.orthonormal measurable_const
    (fun _ _ => rfl) (integrable_zero _ _ _)
  obtain ⟨he,hi⟩ := (free_solution h).incompressible hT.le h.positive e₀.orthonormal
    NegSobolev.zero DivergenceFreeKernel.zero hz
  refine ⟨ρ,w,h,he,ENNReal.div_le_div_right (initial_finite hN h₀ hb hd).2 _,
    hi (symmetric N m b),fun a ha hab t => ?_⟩
  haveI := particleLaw_finite (ν := torusVolume (m+1))
    h.solution.measurable h.solution.nonneg h.solution.mass
  have hv := (initial_occupation hm hb hd h ha hab).current e₀.orthonormal
    (profile_measurable _ t a) (profile_controlled _ t a)
  exact ⟨hv,fun _ hk hdiv hp =>
    realizes h (profile_divergence h₀ ha e₀.orthonormal t) hk hdiv hp hv⟩

end

end Shear

end JabinWang
