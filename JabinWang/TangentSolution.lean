import JabinWang.TangentDynamics

/-!
# Preserving all particle estimates under a tangential perturbation
-/

namespace JabinWang

open MeasureTheory Set Existence Filter
open scoped ENNReal RealInnerProductSpace Topology

variable {N d : ℕ} {κ τ : KernelDistribution d} {ρ : ℝ → Config N d → ℝ}
  {p : Config N d → ℝ} {T s σ : ℝ} {φ : SpaceTime N d → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f : Cell d → ℝ} {e : Fin d → E} {w : Fin N → SpaceTime N d → E}

variable {G : Cell d → E} {θ : ℝ}

/-- A singular solenoidal perturbation in the flat directions and
an external field with vanishing current preserve the same density,
weak gradient and initial trace. The bounds in (9) and (10) use the
norms of the new system. -/
theorem Proposition1Solution.add_tangent (hN : 0 < N) (hT : 0 < T) (hσ : 0 < θ)
    (hle : θ ≤ σ) (e : OrthonormalBasis (Fin d) ℝ E)
    (h : Proposition1Solution p ρ w e F f κ θ σ T)
    (h₀ : absoluteKL (base N d) p ≠ ∞)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (ht : NegSobolev τ) (hu : DivergenceFreeKernel τ)
    (ha : ∀ᵐ t ∂volume.restrict (Icc 0 T), TangentToLaw τ (ρ t))
    (hc : ∀ s ∈ Icc 0 T, NullCurrent ρ e G s)
    (hF : BoundedDivergence (F+G) f e) :
    Proposition1Solution p ρ w e (F+G) f (κ+τ) θ σ T := by
  have hK := hk.add ht
  have hD := hu.div_add_mem hd
  have hi : absoluteKL (base N d) (ρ 0) ≠ ∞ :=
    (densityKL_congr h.initial_law (ae_eq_refl _)).trans_ne h₀
  have htst := h.testing (hσ.trans_le hle) e.orthonormal hi h.nonneg h.mass
  have hl (s) (hs : s ∈ Icc 0 T) :=
    htst.limitsAt e.orthonormal (kernelSplit_chosen hK hD) hs (h.nine s hs).1.fisher
  have he (s) (hs : s ∈ Icc 0 T) : ParticleEquationAt ρ ρ e (F+G) (κ+τ) σ s :=
    (h.equation_at s hs).add_tangent h.measurable h.nonneg hs.1
      (fun t hm => h.mass t (Icc_subset_Icc_right hs.2 hm))
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs.2) ha)
      hk hd ht hu e.orthonormal (hc s hs) (hl s hs).1
  have hv (s) (hs : s ∈ Icc 0 T) : ExtendedDissipation ρ w f (κ+τ) σ s := by
    simpa only [ExtendedDissipation, hu.div_add_action] using h.inequality s hs
  apply ClosedEntropySolution.proposition1 hN hT hσ hle e hK hD hF h₀ _
    h.initial_law h.symmetric h.traces h.limit he
  refine ⟨⟨h.toProbabilityData, (he T (right_mem_Icc.mpr hT.le)).compact, h.gradient,
    h.measurableGradient, (ae_restrict_mem measurableSet_Icc).mono hv⟩, h.nonneg, h.mass,
    hv, fun _ s hs => ?_⟩
  have hm := (h.nine s hs).1
  refine ⟨hm.entropy, hm.fisher, ?_, (hl s hs).1, (hl s hs).2⟩
  simpa only [KernelDissipation, hu.div_add_action] using hm.dissipation

end JabinWang
