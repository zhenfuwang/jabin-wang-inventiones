import JabinWang.DivergenceFreeKernel
import JabinWang.CanonicalRegularization

/-!
# Adding singular interactions and preserving the divergence action
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ} {ι : Type*} {u v : CellAction d ι} {B C : ℝ}
  {κ τ : KernelDistribution d}

theorem PotentialSize.add (hu : PotentialSize u B) (hv : PotentialSize v C) :
    PotentialSize (u + v) (B + C) := by
  obtain ⟨hb, U, hU, hi⟩ := hu
  obtain ⟨hc, V, hV, hj⟩ := hv
  refine ⟨add_nonneg hb hc, U+V, ?_, fun i j => ⟨(hi i j).1.add (hj i j).1,
    fun b => ((hi i j).2.1 b).add ((hj i j).2.1 b), ?_⟩⟩
  · intro i φ hφ
    have hI (j) := (hφ.partial j).integrable_mul_right
      ((memLp_top_of_bound (hi i j).1.aestronglyMeasurable B (hi i j).2.2).integrable le_top)
    have hJ (j) := (hφ.partial j).integrable_mul_right
      ((memLp_top_of_bound (hj i j).1.aestronglyMeasurable C (hj i j).2.2).integrable le_top)
    simp only [Pi.add_apply,hU i φ hφ,hV i φ hφ,add_mul,
      fun j => integral_add (hI j) (hJ j), Finset.sum_add_distrib, neg_add]
  · filter_upwards [(hi i j).2.2, (hj i j).2.2] with x hx hy
    exact (abs_add_le _ _).trans (add_le_add hx hy)

theorem NegSobolev.add (hu : NegSobolev u) (hv : NegSobolev v) :
    NegSobolev (u + v) := by
  obtain ⟨B, hB⟩ := hu
  obtain ⟨C, hC⟩ := hv
  exact ⟨_, hB.add hC⟩

theorem kernelDiv_add (κ τ : KernelDistribution d) :
    kernelDiv (κ + τ) = kernelDiv κ + kernelDiv τ := by
  funext i φ
  simp only [kernelDiv, Pi.add_apply, Finset.sum_add_distrib, neg_add]

theorem DivergenceFreeKernel.div_add (h : DivergenceFreeKernel τ) (κ : KernelDistribution d)
    {φ : Cell d → ℝ} (hf : PeriodicTest φ) :
    kernelDiv (κ + τ) () φ = kernelDiv κ () φ := by
  rw [kernelDiv_add]
  simp only [Pi.add_apply, h _ hf, add_zero]

theorem DivergenceFreeKernel.div_add_mem (h : DivergenceFreeKernel τ)
    (hk : NegSobolev (kernelDiv κ)) : NegSobolev (kernelDiv (κ + τ)) := by
  rw [kernelDiv_add]
  exact hk.add h.div_mem

/-- This equality holds for every particle law, even before using
Fisher information to justify convergence of the regularizations. -/
theorem DivergenceFreeKernel.div_add_action {N : ℕ} (h : DivergenceFreeKernel τ)
    (κ : KernelDistribution d) (μ : Measure (ℝ × (Fin N → Cell d))) :
    kernelParticleDivergence μ (κ + τ) = kernelParticleDivergence μ κ := by
  have he (n : ℕ) : regularizedAction (kernelDiv (κ + τ)) () n =
      regularizedAction (kernelDiv κ) () n := by
    funext x
    apply h.div_add
    exact periodized_smooth
      ((smallBump (Cell d) n).contDiff_normed.comp (contDiff_const.sub contDiff_id))
      (((smallBump (Cell d) n).hasCompactSupport_normed (μ := volume)).comp_homeomorph
        (Homeomorph.subLeft x))
  simp only [kernelParticleDivergence, particleAction, he]

end JabinWang
