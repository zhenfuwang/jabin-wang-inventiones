import JabinWang.PeriodicCoordinatePerturbation

/-!
# Exact current criteria for existence in the transverse class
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


variable {m : ℕ} {c : Fin m ↪ Fin d}

variable {e₀ : OrthonormalBasis (Fin d) ℝ E}

namespace CoordinateSolution

variable (h : CoordinateSolution c p ρ w e₀ H K θ σ T) (ha : TransverseDrift c e₀ G τ)
include h ha

omit ha in
theorem external (ht : t ∈ Icc 0 T) : ParticleCurrent ρ (smoothField e₀ H) t := by
  haveI := particleLaw_finite h.solution.measurable h.solution.nonneg
    (fun _ hs => h.solution.mass _ (Icc_subset_Icc_right ht.2 hs))
  exact (h.solution.equation_at t ht).current e₀ (h.coefficients.field e₀.orthonormal).measurable

omit ha in
theorem subtract (ht : t ∈ Icc 0 T) (hi : ParticleCurrent ρ (smoothField e₀ H + G) t) :
    ParticleCurrent ρ G t := by
  intro i
  refine ((hi i).sub (h.external ht i)).congr (ae_of_all _ fun z => ?_)
  simp

theorem necessary (hu : CompactEntropySolution μ v e₀ (smoothField e₀ H + G)
    (classicalDivergence H) (functionKernel K + τ) σ T) (hi : μ 0 =ᵐ[base N d] p)
    (ht : t ∈ Ico 0 T) : ParticleCurrent ρ G t := by
  have hx := hu.congr (h.identifies ha hu hi).version
  have hd := hx.testing h.positive e₀.orthonormal h.resolved.selected.finite
    h.solution.nonneg h.solution.mass
  have hn := norm_le_sum_abs_inner_of_expansion e₀.orthonormal (fun v => by
    simpa only [real_inner_comm v] using (e₀.sum_repr' v).symm)
  exact h.subtract (Ico_subset_Icc_self ht)
    (hd.current_before e₀.orthonormal hn (h.coefficients.field_add e₀.orthonormal
      ha.field).measurable ht)

/-- The local integrability test uses the smooth comparison law alone.
It is necessary even if a different weak solution is allowed. -/
theorem existence_iff :
    (∃ μ, EntropySolution μ e₀ (smoothField e₀ H + G) (classicalDivergence H)
        (functionKernel K + τ) σ T ∧ μ 0 =ᵐ[base N d] p) ↔
      ∀ t ∈ Ioo 0 T, ParticleCurrent ρ G t := by
  constructor
  · rintro ⟨μ,⟨v,hv⟩,hi⟩ t ht
    exact h.necessary ha hv hi ⟨ht.1.le,ht.2⟩
  · exact fun hi => ⟨ρ,⟨w,h.compact ha hi⟩,h.solution.initial_law⟩

/-- Testing also at the last time requires the current on the whole
interval. This is the precise condition for the Proposition 1 conclusion. -/
theorem proposition_iff :
    (∃ μ v, Proposition1Solution p μ v e₀ (smoothField e₀ H + G) (classicalDivergence H)
      (functionKernel K + τ) θ σ T) ↔ ParticleCurrent ρ G T := by
  constructor
  · rintro ⟨μ,v,hv⟩
    have hx := h.identifies ha hv.toCompactEntropySolution hv.initial_law
    have ht := right_mem_Icc.mpr h.time.le
    haveI := particleLaw_finite hv.measurable hv.nonneg hv.mass
    have hu := (hv.equation_at _ ht).current e₀ (h.coefficients.field_add e₀.orthonormal
      ha.field).measurable
    exact h.subtract ht ((hx.version.current_iff le_rfl).mp hu)
  · exact fun hi => ⟨ρ,w,h.proposition ha hi⟩

end CoordinateSolution

end PeriodicFlow

end JabinWang
