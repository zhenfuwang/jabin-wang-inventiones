import JabinWang.PeriodicDriftModel
import JabinWang.CurrentTraces

/-!
# Selecting a trace with an equation on every shorter prefix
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

/-- A representative selected from Definition 2. At the last time a
cluster value suffices. There is no assumption of a finite external
current up to the terminal time. -/
structure Selected (ρ : ℝ → Config N d → ℝ) (w : Fin N → SpaceTime N d → E)
    (e : Fin d → E) (F : Cell d → E) (f : Cell d → ℝ) (κ : KernelDistribution d)
    (σ T : ℝ) : Prop extends ClosedEntropySolution ρ w e F f κ σ T where
  finite : absoluteKL (base N d) (ρ 0) ≠ ∞
  traces : ∃ B, ClosedTraces ρ ρ (fun _ _ => 1) T (fun _ => B)
  before : ∀ t ∈ Ico 0 T, ParticleEquationAt ρ ρ e F κ σ t

theorem select_particle (hN : 0 < N) (ht : 0 < T) (hσ : 0 < σ)
    (e₀ : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e₀)
    (h : CompactEntropySolution ρ w e₀ F f κ σ T)
    (h₀ : absoluteKL (base N d) (ρ 0) ≠ ∞) :
    ∃ μ, ParticleVersion ρ μ T ∧ Selected μ w e₀ F f κ σ T := by
  obtain ⟨μ,hv,hc,B,htr⟩ := h.selection hN ht hσ e₀ hk hd hF h₀
  have hself := hv.closed htr
  have hid := hv.symm.trans hv
  have hμ := hv.initial_absolute.symm.trans_ne h₀
  exact ⟨μ,hv,hc,hμ,⟨B,hself⟩,fun _ hs =>
    hc.equation_before ht hσ e₀ hk hd hF.measurable hμ hid hself hs⟩

theorem selected_of_proposition (h : Proposition1Solution p ρ w e F f κ θ σ T)
    (h₀ : absoluteKL (base N d) p ≠ ∞) : Selected ρ w e F f κ σ T :=
  ⟨h.toClosedEntropySolution,(densityKL_congr h.initial_law (ae_eq_refl _)).trans_ne h₀,
    h.traces,fun t ht => h.equation_at t ⟨ht.1,ht.2.le⟩⟩

theorem Selected.localTrace (h : Selected ρ w e F f κ σ T) : LocalTrace ρ T := by
  obtain ⟨_,ha⟩ := h.traces
  exact fun _ hf => jointLimit_interior_continuous ha.localLimit hf.1.continuous.measurable hf.2.2

theorem Selected.trace_before (h : Selected ρ w e F f κ σ T) (hT : t < T) :
    JointTraceContinuous ρ t := h.localTrace.prefix hT

theorem Selected.projected_before (e₀ : OrthonormalBasis (Fin d) ℝ E)
    (h : Selected ρ w e₀ F f κ σ T) (hm : DriftModel f κ H K) (ht : t ∈ Ico 0 T) :
    ProjectedLaw ρ w e₀ F κ H K σ t :=
  hm.projected e₀ ⟨ht.1,ht.2.le⟩ h.toClosedEntropySolution h.finite
    (h.trace_before ht.2) (fun _ hs => h.before _ (Icc_subset_Ico_right ht.2 hs))

/-- The terminal identity only uses the cluster value for this observable.
No current estimate at T is needed for components it ignores. -/
theorem Selected.projected (e₀ : OrthonormalBasis (Fin d) ℝ E)
    (h : Selected ρ w e₀ F f κ σ T) (hm : DriftModel f κ H K) (ht : t ∈ Icc 0 T) :
    ProjectedLaw ρ w e₀ F κ H K σ t := by
  rcases ht.2.eq_or_lt with hT|hT
  · subst t
    obtain ⟨_,ha⟩ := h.traces
    have hb := particle_budget e₀ h.toClosedEntropySolution h.finite ht h.localTrace
    refine ⟨hb,particle_production e₀ h.toClosedEntropySolution h.finite ht
      (hm.work ht h.toClosedEntropySolution),fun φ hf hv => ?_⟩
    exact balance_at_cluster ht.1 hf ha.terminal
      (h.localTrace.integrable hb.nonneg hb.mass ht (generator_test hm.test σ hf))
      fun s hs => (h.projected_before e₀ hm hs).balance φ hf hv
  exact h.projected_before e₀ hm ⟨ht.1,hT⟩

theorem projected_of_proposition (e₀ : OrthonormalBasis (Fin d) ℝ E)
    (hT : 0 < T) (hm : DriftModel f κ H K) (ht : t ∈ Icc 0 T)
    (h : Proposition1Solution p ρ w e₀ F f κ θ σ T) (h₀ : absoluteKL (base N d) p ≠ ∞) :
    ProjectedLaw ρ w e₀ F κ H K σ t :=
  hm.projected e₀ ht h.toClosedEntropySolution (selected_of_proposition h h₀).finite
    (fun _ hf => ((h.limit.jointTraceContinuous hT) _ hf).mono (Icc_subset_Icc_right ht.2))
    (fun _ hs => h.equation_at _ (Icc_subset_Icc_right ht.2 hs))

end PeriodicFlow

end JabinWang
