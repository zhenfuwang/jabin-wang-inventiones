import JabinWang.ShearInitialMoment
import JabinWang.ShearWellPosed

/-!
# The sharp threshold for probability and entropy solutions in a parallel shear
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Waves Concentration
open Set hiding center
open scoped Topology RealInnerProductSpace ContDiff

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

theorem initial_heat_flow (hN : 0 < N) (hm : 0 < m) (hb : 0 ≤ b) (hd : b < m)
    (hT : 0 < T) (hθ : 0 < θ) (hle : θ ≤ σ) (e₀ : OrthonormalBasis (Fin (m+1)) ℝ E) :
    ∃ ρ w, HeatFlow (initial N m b) ρ w e₀ θ σ T :=
  heat_flow hN hT hθ hle e₀ (initial_finite hN hm hb hd).1 (initial_lifted hN hm hb hd)

/-- Increase the target exponent slightly to include shears at
and below the inverse-square scale. -/
theorem initial_occupation (hm : 2 < m) (hb : 0 ≤ b) (hd : b < m)
    (h : HeatFlow (initial N m b) ρ w e₀ θ σ T) (ha : a < m)
    (hab : a + b < (m:ℝ) + 2) : Occupation ρ T a := by
  have hm' : (2 : ℝ) < m := by exact_mod_cast hm
  have h₀ : 0 < m := by omega
  have hw : max 2 a < min (m:ℝ) (m + 2 - b) := by
    rw [max_lt_iff,lt_min_iff,lt_min_iff]
    exact ⟨⟨hm',by linarith⟩,ha,by linarith⟩
  obtain ⟨a',h₁,h₂⟩ := exists_between hw
  obtain ⟨h₁,h₁'⟩ := max_lt_iff.mp h₁
  obtain ⟨h₂,h₂'⟩ := lt_min_iff.mp h₂
  have hi := (initial_moment h.particles h₀ (sub_nonneg.mpr h₁.le) hb hd).mpr (by linarith)
  exact (heat_occupation h h₁ h₂ hi).mono h₀ h₁'.le

theorem initial_realizes (hm : 2 < m) (hb : 0 ≤ b) (hd : b < m)
    (h : HeatFlow (initial N m b) ρ w e₀ θ σ T) (ha : a < m)
    (hab : a + b < (m:ℝ) + 2) (hF : BoundedDivergence (field e₀ g) 0 e₀)
    (hk : NegSobolev κ) (hdiv : DivergenceFreeKernel κ) (hp : Parallel κ)
    (hg : Measurable g) (hu : Controlled g a) :
    Realizes (initial N m b) ρ w e₀ g κ θ σ T :=
  realizes_of_occupation h hF hk hdiv hp hg hu (initial_occupation hm hb hd h ha hab)

/-- The *same* heat trajectory works simultaneously for all amplitudes,
all powers below the threshold and all admissible parallel interactions. -/
theorem sharp (hm : 2 < m) (hb : 0 ≤ b) (hd : b < m)
    (h : HeatFlow (initial N m b) ρ w e₀ θ σ T)
    (ha : 0 ≤ a) (ha' : a < m) (ht : 0 < t)
    (hk : NegSobolev κ) (hdiv : DivergenceFreeKernel κ) (hp : Parallel κ) :
    let F := field e₀ (profile t a)
    let p := initial N m b
    (Realizes p ρ w e₀ (profile t a) κ θ σ T ↔ a + b < (m:ℝ) + 2) ∧
    ((∃ μ, EntropySolution μ e₀ F 0 κ σ T ∧ μ 0 =ᵐ[base N m] p) ↔ a + b < (m:ℝ) + 2) ∧
    ((∃ μ, ProbabilityData μ T ∧ CompactParticleEquation μ e₀ F κ σ T ∧
      μ 0 =ᵐ[base N m] p) ↔ a + b < (m:ℝ) + 2) ∧
    (NoFlow e₀ F κ p ↔ (m:ℝ) + 2 ≤ a + b) := by
  intro F p
  have h₀ : 0 < m := by omega
  have hF := profile_divergence h₀ ha' e₀.orthonormal t
  have hr := fun h' : a + b < (m:ℝ) + 2 =>
    initial_realizes hm hb hd h ha' h' hF hk hdiv hp (profile_measurable _ _ _)
      (profile_controlled _ _ _)
  have hn := fun h' : (m:ℝ) + 2 ≤ a + b =>
    no_flow h.particles h₀ ha hb hd h' e₀ hp (profile_measurable _ t _)
      (profile_dominates _ ht _)
  have he (μ : ℝ → State N m → ℝ) (hq : ProbabilityData μ T)
      (hv : CompactParticleEquation μ e₀ F κ σ T) (hi : μ 0 =ᵐ[base N m] p) :
      a + b < (m:ℝ) + 2 := lt_of_not_ge fun h' => hn h' T h.time σ μ hi hq hv
  exact ⟨⟨fun r => he ρ r.solution.toProbabilityData r.solution.equation r.solution.initial_law,hr⟩,
    ⟨fun ⟨μ,⟨_,hv⟩,hi⟩ => he μ hv.toProbabilityData hv.equation hi,
      fun h' => ⟨ρ,⟨w,(hr h').solution.toCompactEntropySolution⟩,(hr h').solution.initial_law⟩⟩,
    ⟨fun ⟨μ,hq,hv,hi⟩ => he μ hq hv hi,fun h' => ⟨ρ,(hr h').solution.toProbabilityData,
      (hr h').solution.equation,(hr h').solution.initial_law⟩⟩,
    ⟨fun r => le_of_not_gt fun h' => r T h.time σ ρ (hr h').solution.initial_law
      (hr h').solution.toProbabilityData (hr h').solution.equation,hn⟩⟩

end

end Shear

end JabinWang
