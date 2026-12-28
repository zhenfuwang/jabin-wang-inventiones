import JabinWang.ShearTilted

/-!
# Sharp solvability thresholds with longitudinal dependence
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

open Real Waves

variable {a b : ℝ} {u : Cell m → ℝ}

variable {t : ℝ}

theorem initial_admissible (hN : 0 < N) (hm : 2 < m) (hb : 0 ≤ b) (hd : b < m)
    (ha : 0 ≤ a) (ha' : a < m) (ht : 0 < t) :
    Admissible (initial N m b) (profile t a) 1 1 ↔ a + b < (m : ℝ) + 2 := by
  let e := EuclideanSpace.basisFun (Fin (m+1)) ℝ
  have hm₀ : 0 < m := by omega
  obtain ⟨ρ,w,h⟩ := initial_heat_flow hN hm₀ hb hd one_pos one_pos le_rfl e
  have hf := profile_divergence hm₀ ha' e.orthonormal t
  have hq := lifted_iff h hf NegSobolev.zero DivergenceFreeKernel.zero (parallel_zero m)
    (profile_measurable m t a) ((power_integrable hm₀ ha').const_mul t)
  exact hq.symm.trans (sharp hm hb hd h ha ha' ht NegSobolev.zero
    DivergenceFreeKernel.zero (parallel_zero m)).1

/-- Removing longitudinal uniformity still gives the same threshold.
The theorem also allows the interaction to have nonzero divergence. -/
theorem tilted_threshold (hN : 0 < N) (hm : 2 < m) (hb : 0 ≤ b) (hd : b < m)
    (ha : 0 ≤ a) (ha' : a < m) (ht : 0 < t)
    (hT : 0 < T) (hθ : 0 < θ) (hle : θ ≤ σ) (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hk : NegSobolev κ) (hdiv : NegSobolev (kernelDiv κ)) (hp : Parallel κ) :
    let p := tilted N m b
    let F := field e (profile t a)
    ((∃ ρ w, Solution p ρ w e (profile t a) κ θ σ T) ↔ a + b < (m : ℝ) + 2) ∧
    ((∃ ρ, EntropySolution ρ e F 0 κ σ T ∧ ρ 0 =ᵐ[base N m] p) ↔ a + b < (m : ℝ) + 2) ∧
    ((∃ ρ, ProbabilityData ρ T ∧ CompactParticleEquation ρ e F κ σ T ∧
       ρ 0 =ᵐ[base N m] p) ↔ a + b < (m : ℝ) + 2) ∧
    (NoFlow e F κ p ↔ (m : ℝ) + 2 ≤ a + b) := by
  intro p F
  have hm₀ : 0 < m := by omega
  have hf := (tilted_finite hN hm₀ hb hd).1
  have hg := profile_divergence hm₀ ha' e.orthonormal t
  have hi : Admissible p (profile t a) 1 1 ↔ a + b < (m : ℝ) + 2 :=
    (tilted_admissible hm₀ hb hd).trans (initial_admissible hN hm hb hd ha ha' ht)
  obtain ⟨h₁,h₂,h₃⟩ := criterion hN hT hθ hle e hk hdiv hp hg hf
  refine ⟨h₁.trans hi,h₂.trans hi,h₃.trans hi,⟨fun hn => le_of_not_gt fun h => ?_,?_⟩⟩
  · obtain ⟨ρ,hρ,heq,h₀⟩ := (h₃.trans hi).mpr h
    exact hn T hT σ ρ h₀ hρ heq
  intro h
  have h₂' : 2 < a := by linarith
  apply no_flow_of_moment h₂' ha'.le e hp (profile_measurable m t a) (profile_dominates m ht a)
  exact fun hu => h.not_gt (hi.mp ((profile_moment_iff hN hf ht h₂' ha').mpr hu))

end

end Shear

end JabinWang
