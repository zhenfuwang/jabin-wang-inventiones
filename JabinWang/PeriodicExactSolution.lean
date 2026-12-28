import JabinWang.PeriodicObservedModel

/-!
# Exact dissipation and uniqueness for Definition 2 representatives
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

/-- Starting from a solution of Definition 2, keep the original weak
gradient, and change only a null set of time slices. -/
theorem exact_solution (hN : 0 < N) (ht : 0 < T) (hσ : 0 < σ)
    (e₀ : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e₀)
    (hm : ObservedModel A e₀ F f κ H K)
    (h : CompactEntropySolution ρ w e₀ F f κ σ T)
    (hi : absoluteKL (base N d) (ρ 0) ≠ ∞) (h₀ : DeterminesEntropy A (ρ 0)) :
    ∃ μ, ExactSolution A ρ μ w e₀ F f κ H K σ T := by
  obtain ⟨μ,hv,hs⟩ := select_particle hN ht hσ e₀ hk hd hF h hi
  exact ⟨μ,hs.exactSolution e₀ ht.le hσ.le hv hm h₀⟩

theorem exact_of_endpoint (ht : 0 < T) (hσ : 0 < σ)
    (e₀ : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e₀)
    (hm : ObservedModel A e₀ F f κ H K)
    (h : EndpointSolution ρ μ w e₀ F f κ σ T)
    (hi : absoluteKL (base N d) (ρ 0) ≠ ∞) (h₀ : DeterminesEntropy A (ρ 0)) :
    ExactSolution A ρ μ w e₀ F f κ H K σ T := by
  obtain ⟨B,htr⟩ := h.traces
  have hs := h.version.closed htr
  have hj := h.version.initial_absolute.symm.trans_ne hi
  have ha : Selected μ w e₀ F f κ σ T :=
    ⟨h.solution,hj,⟨B,hs⟩,fun _ ht' => h.solution.equation_before ht hσ e₀ hk hd hF.measurable
      hj (h.version.symm.trans h.version) hs ht'⟩
  exact ha.exactSolution e₀ ht.le hσ.le h.version hm h₀

namespace ExactSolution

variable (h : ExactSolution A ρ μ w e F f κ H K σ T)
include h

theorem limit : JointLimit ρ μ T :=
  h.version.symm.jointLimit (h.path.limit h.selected.measurable h.selected.nonneg)

theorem strong (ht : t ∈ Icc 0 T) : StrongTraceAt ρ μ T t (μ t) :=
  h.path.strong_trace h.version ht

theorem at_cluster {r : ℝ → Cell d → ℝ} {B : ℝ → ℝ}
    (hq : ClosedTraces ρ ν r T B) (ht : t ∈ Icc 0 T) : ν t =ᵐ[base N d] μ t :=
  hq.eq_of_limit ht h.selected.measurable.of_uncurry_left (h.selected.nonneg t)
    (h.selected.mass t ht) fun φ hf => h.limit.limit t ht φ hf.1.continuous.measurable hf.2.2

variable (h' : ExactSolution A ξ ν v e G f' τ H K σ T) (hi : ρ 0 =ᵐ[base N d] ξ 0)
include h' hi

theorem unique (ht : t ∈ Icc 0 T) : μ t =ᵐ[base N d] ν t :=
  h.path.unique h'.path (h.version.initial.symm.trans (hi.trans h'.version.initial)) ht

theorem same_law : ParticleVersion ρ ξ T :=
  h.version.trans ((show ParticleVersion μ ν T from
    ⟨h.selected.measurable,h'.selected.measurable,h.unique h' hi (left_mem_Icc.mpr h.path.time),
      (ae_restrict_mem measurableSet_Icc).mono fun _ hs => h.unique h' hi hs⟩).trans h'.version.symm)

end ExactSolution

theorem ExactSolution.same_gradient (e₀ : OrthonormalBasis (Fin d) ℝ E)
    (h : ExactSolution A ρ μ w e₀ F f κ H K σ T)
    (h' : ExactSolution A ξ ν v e₀ G f' τ H K σ T) (hi : ρ 0 =ᵐ[base N d] ξ 0) (i : Fin N) :
    w i =ᵐ[configurationMeasure (torusVolume d) N T] v i := by
  have ht := right_mem_Icc.mpr h.path.time
  have ha := gradient_prefix e₀ h.selected.toClosedEntropySolution h.selected.finite ht
  have hb := gradient_prefix e₀ h'.selected.toClosedEntropySolution h'.selected.finite ht
  exact (ha.congr_density hb.probability ((ae_restrict_mem measurableSet_Icc).mono
    fun _ hs => h.unique h' hi hs)).unique e₀ hb i

/-- Uniqueness for the input versions of Definition 2. The two fields
and kernels may be different in directions unseen by the common tests. -/
theorem particle_uniqueness (hN : 0 < N) (ht : 0 < T) (hσ : 0 < σ)
    (e₀ : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e₀)
    (hk' : NegSobolev τ) (hd' : NegSobolev (kernelDiv τ)) (hG : BoundedDivergence G f' e₀)
    (hm : ObservedModel A e₀ F f κ H K) (hm' : ObservedModel A e₀ G f' τ H K)
    (h : CompactEntropySolution ρ w e₀ F f κ σ T)
    (h' : CompactEntropySolution ξ v e₀ G f' τ σ T)
    (hi : absoluteKL (base N d) (ρ 0) ≠ ∞) (h₀ : DeterminesEntropy A (ρ 0))
    (he : ρ 0 =ᵐ[base N d] ξ 0) :
    ParticleVersion ρ ξ T ∧
    ∀ i, w i =ᵐ[configurationMeasure (torusVolume d) N T] v i := by
  obtain ⟨μ,hu⟩ := exact_solution hN ht hσ e₀ hk hd hF hm h hi h₀
  obtain ⟨ν,hv⟩ := exact_solution hN ht hσ e₀ hk' hd' hG hm' h'
    ((densityKL_congr he.symm (ae_eq_refl _)).trans_ne hi) (h₀.congr he)
  exact ⟨hu.same_law hv he,hu.same_gradient e₀ hv he⟩

end PeriodicFlow

end JabinWang
