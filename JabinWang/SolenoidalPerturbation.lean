import JabinWang.TangentCurrent
import JabinWang.TangentSolution

/-!
# Adding singular solenoidal velocities to a particle system
-/

namespace JabinWang

open MeasureTheory Set Existence Filter
open scoped ENNReal RealInnerProductSpace Topology

variable {N d : ℕ} {κ τ : KernelDistribution d} {ρ : ℝ → Config N d → ℝ}
  {p : Config N d → ℝ} {T s σ : ℝ} {φ : SpaceTime N d → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f : Cell d → ℝ} {e : Fin d → E} {w : Fin N → SpaceTime N d → E}

variable {G : Cell d → E} {θ : ℝ}

theorem BoundedDivergence.add {g : Cell d → ℝ}
    (h : BoundedDivergence F f e) (k : BoundedDivergence G g e) :
    BoundedDivergence (F+G) (f+g) e := by
  refine ⟨h.measurable.add k.measurable, fun a => (h.periodic a).add (k.periodic a),
    h.div_measurable.add k.div_measurable, fun a => (h.div_periodic a).add (k.div_periodic a),
    h.div_mem.add k.div_mem, fun ψ hψ => ?_⟩
  obtain ⟨hi,hu⟩ := h.divergence ψ hψ
  obtain ⟨hj,hv⟩ := k.divergence ψ hψ
  simp only [Pi.add_apply, inner_add_left, add_mul, Finset.sum_add_distrib]
  refine ⟨hi.add hj, ?_⟩
  rw [integral_add (hψ.integrable_mul_right (h.div_mem.integrable le_top))
      (hψ.integrable_mul_right (k.div_mem.integrable le_top)),
    integral_add hi hj, hu,hv,neg_add]

/-- Singular interaction and unbounded velocity can be added simultaneously.
Only the original solution, its symmetries and the two distributional
conditions on the perturbations are used. -/
theorem Proposition1Solution.add_solenoidal (hN : 0 < N) (hT : 0 < T) (hσ : 0 < θ)
    (hle : θ ≤ σ) (e : OrthonormalBasis (Fin d) ℝ E)
    (h : Proposition1Solution p ρ w e F f κ θ σ T)
    (h₀ : absoluteKL (base N d) p ≠ ∞)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (ht : NegSobolev τ) (hu : DivergenceFreeKernel τ) (hG : BoundedDivergence G 0 e)
    (hm : UniformCoordinates ρ T)
    (ha : ∀ᵐ t ∂volume.restrict (Icc 0 T), TangentToLaw τ (ρ t) ∧ TangentField G e (ρ t)) :
    Proposition1Solution p ρ w e (F+G) f (κ+τ) θ σ T := by
  apply h.add_tangent hN hT hσ hle e h₀ hk hd ht hu (ha.mono fun _ ht => ht.1)
  · intro s hs
    exact (hm.restrict hs.2).nullCurrent hs.1 h.measurable h.nonneg
      (fun t ht => h.mass t (Icc_subset_Icc_right hs.2 ht)) hG
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs.2)
        (ha.mono fun _ ht => ht.2))
  · simpa only [add_zero] using hF.add hG

end JabinWang
