import JabinWang.PeriodicExactSolution

/-!
# Identifying all weak solutions with a prescribed evolution
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ENNReal RealInnerProductSpace

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

variable {k g : Config N d → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {w : Fin N → SpaceTime N d → E} {e : Fin d → E} {a : Axis N d}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}

variable {K H : Fin d → Cell d → ℝ} {τ : KernelDistribution d}
  {u : Cell d → ℝ} {i l : Fin N} {j : Fin d}

variable {μ ν : ℝ → Config N d → ℝ} {v : Fin N → SpaceTime N d → E}
  {G : Cell d → E} {f' : Cell d → ℝ} {θ : ℝ}

variable {A : (Config N d → ℝ) → Prop} {ξ : ℝ → Config N d → ℝ}

/-- Agreement with the selected evolution at time zero, almost everywhere
in time and at every essential time trace, with the same weak gradient. -/
structure Identifies (ρ μ : ℝ → Config N d → ℝ) (w v : Fin N → SpaceTime N d → E)
    (T : ℝ) : Prop where
  version : ParticleVersion ρ μ T
  limit : JointLimit ρ μ T
  strong : ∀ t ∈ Icc 0 T, StrongTraceAt ρ μ T t (μ t)
  gradient : ∀ i, w i =ᵐ[configurationMeasure (torusVolume d) N T] v i

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem Identifies.traces (h : Identifies ρ μ w v T)
    {r : ℝ → Cell d → ℝ} {B : ℝ → ℝ} (htr : ClosedTraces ρ ν r T B)
    (ht : t ∈ Icc 0 T) : ν t =ᵐ[base N d] μ t :=
  htr.eq_of_limit ht h.limit.measurable.of_uncurry_left (h.limit.nonneg t)
    (h.limit.mass t ht) fun φ hf => h.limit.limit t ht φ hf.1.continuous.measurable hf.2.2

theorem exact_of_proposition (e₀ : OrthonormalBasis (Fin d) ℝ E)
    (ht : 0 ≤ T) (hσ : 0 ≤ σ) (hm : ObservedModel A e₀ F f κ H K)
    (h : Proposition1Solution p ρ w e₀ F f κ θ σ T)
    (hi : absoluteKL (base N d) p ≠ ∞) (h₀ : DeterminesEntropy A p) :
    ExactSolution A ρ ρ w e₀ F f κ H K σ T :=
  (selected_of_proposition h hi).exactSolution e₀ ht hσ
    ⟨h.measurable,h.measurable,ae_eq_refl _,ae_of_all _ fun _ => ae_eq_refl _⟩ hm
    (h₀.congr h.initial_law.symm)

theorem ExactSolution.identifies (e₀ : OrthonormalBasis (Fin d) ℝ E)
    (h : ExactSolution A μ μ v e₀ G f' τ H K σ T)
    (hN : 0 < N) (ht : 0 < T) (hσ : 0 < σ)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e₀)
    (hm : ObservedModel A e₀ F f κ H K)
    (hρ : CompactEntropySolution ρ w e₀ F f κ σ T)
    (hi : ρ 0 =ᵐ[base N d] μ 0) : Identifies ρ μ w v T := by
  have hj := (densityKL_congr hi (ae_eq_refl _)).trans_ne h.selected.finite
  obtain ⟨ν,ha⟩ := exact_solution hN ht hσ e₀ hk hd hF hm hρ hj (h.path.initial.congr hi.symm)
  have hv := ha.same_law h hi
  exact ⟨hv,hv.symm.jointLimit h.limit,fun _ hs => h.path.strong_trace hv hs,ha.same_gradient e₀ h hi⟩

end PeriodicFlow

end JabinWang
