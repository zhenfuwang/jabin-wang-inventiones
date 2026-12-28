import JabinWang.CollisionSize
import JabinWang.DualNorm
import JabinWang.BoundedKernel
import JabinWang.KernelDrift

/-!
# A bounded substitute for the divergence of a distributional interaction
-/

namespace JabinWang
namespace DivergenceEstimate

open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace

noncomputable section

variable {N d : ℕ} {κ : KernelDistribution d}
  {U : Fin d → Cell d → ℝ} {B : ℝ}


/-- Represent the same divergence by a bounded vector field whose
size is controlled by the negative norm of the divergence alone.
The potential is centered and zero on the lattice. -/
theorem representative (h : NegSobolev (kernelDiv κ)) :
    ∃ U, KernelSplit (functionKernel U) 0 U (2 * negativeNorm (kernelDiv κ)) ∧
      ∀ φ, PeriodicTest φ → kernelDiv κ () φ = kernelDiv (functionKernel U) () φ := by
  let D := negativeNorm (kernelDiv κ)
  obtain ⟨hD, V, hv, hm⟩ := h.attained
  let c := fun i j => ∫ x, V i j x ∂torusVolume d
  have hi (i j) : Integrable (V i j) (torusVolume d) :=
    Integrable.of_bound (hm i j).1.aestronglyMeasurable D (hm i j).2.2
  have hb (j) : |c () j| ≤ D := by
    simpa [c, Real.norm_eq_abs] using
      norm_integral_le_of_norm_le (f := V () j) (integrable_const (μ := torusVolume d) D)
        (hm () j).2.2
  have hD' : 0 ≤ 2 * D := by unfold D; positivity
  have pass (j : Fin d) := by
    letI : Nonempty (Fin d) := ⟨j⟩
    have hx : ∀ᵐ x ∂torusVolume d, |V () j x - c () j| ≤ 2 * D := by
      filter_upwards [(hm () j).2.2] with x hx
      exact (abs_sub _ _).trans ((add_le_add hx (hb j)).trans_eq (two_mul D).symm)
    exact periodic_zero_version hD' ((hm () j).1.sub_const (c () j))
      (fun z x => congrArg (· - c () j) ((hm () j).2.1 z x)) hx
  choose U hUm hUp hUb hzero hae using pass
  refine ⟨U, ⟨fun _ _ => measurable_const, fun _ _ _ _ => rfl, ?_, fun _ _ => rfl,
    hUm, hUp, hUb, hzero, ?_, ?_, fun _ _ => rfl⟩, ?_⟩
  · intro i j x
    simpa only [Pi.zero_apply, abs_zero] using hD'
  · intro j
    rw [integral_congr_ae (hae j), integral_sub (hi () j) (integrable_const _),
      integral_const, measureReal_univ_eq_one, one_smul]
    exact sub_self _
  · intro i φ _
    simp [functionKernel]
  · intro φ hφ
    rw [hv.sub_const hi c () φ hφ]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ =>
      integral_congr_ae ((hae j).symm.mul (ae_eq_refl (cellPartial j φ))))

theorem action (h : ∀ φ, PeriodicTest φ →
    kernelDiv κ () φ = kernelDiv (functionKernel U) () φ)
    (μ : Measure (ℝ × (Fin N → Cell d))) :
    kernelParticleDivergence μ κ = kernelParticleDivergence μ (functionKernel U) := by
  have he (n : ℕ) : regularizedAction (kernelDiv κ) () n =
      regularizedAction (kernelDiv (functionKernel U)) () n := by
    funext x
    apply h
    exact periodized_smooth
      ((smallBump (Cell d) n).contDiff_normed.comp (contDiff_const.sub contDiff_id))
      (((smallBump (Cell d) n).hasCompactSupport_normed (μ := volume)).comp_homeomorph
        (Homeomorph.subLeft x))
  simp only [kernelParticleDivergence, particleAction, he]

end

end DivergenceEstimate

end JabinWang
