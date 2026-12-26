import JabinWang.KernelDecomposition
import JabinWang.KernelDrift

/-!
# Distributionally divergence-free interactions

For a divergence-free kernel, the original potential of Definition 1
already has zero double divergence. We choose a representative that
vanishes on the lattice and take the vector potential to be zero.
-/

namespace JabinWang
open MeasureTheory

variable {d : ℕ} {κ : KernelDistribution d} {B : ℝ}

/-- Distributional divergence zero, tested only on smooth periodic functions. -/
def DivergenceFreeKernel (κ : KernelDistribution d) : Prop :=
  ∀ φ, PeriodicTest φ → kernelDiv κ () φ = 0

theorem DivergenceFreeKernel.div_size (h : DivergenceFreeKernel κ) :
    PotentialSize (kernelDiv κ) 0 := by
  refine ⟨le_rfl, 0, ?_, fun _ _ => ⟨measurable_const, fun _ _ => rfl, by simp⟩⟩
  rintro ⟨⟩ φ hφ
  simp [h φ hφ]

theorem DivergenceFreeKernel.div_mem (h : DivergenceFreeKernel κ) :
    NegSobolev (kernelDiv κ) := ⟨0, h.div_size⟩

theorem DivergenceFreeKernel.norm_eq (h : DivergenceFreeKernel κ) :
    kernelNorm κ = negativeNorm κ := by
  rw [kernelNorm, le_antisymm h.div_size.norm_le (negativeNorm_nonneg _), add_zero]

theorem DivergenceFreeKernel.split (h : DivergenceFreeKernel κ) (hk : PotentialSize κ B) :
    ∃ W, KernelSplit κ W 0 B := by
  obtain ⟨hB, V, hV, hv⟩ := hk
  have hW (i j : Fin d) := by
    letI : Nonempty (Fin d) := ⟨i⟩
    exact periodic_zero_version hB (hv i j).1 (hv i j).2.1 (hv i j).2.2
  choose W hm hp hb hz he using hW
  refine ⟨W, hm, hp, hb, hz, fun _ => measurable_const, fun _ _ _ => rfl,
    fun _ _ => by simpa using hB, by simp, by simp, ?_, ?_⟩
  · intro i φ hφ
    simp only [hV i φ hφ, Pi.zero_apply, zero_mul, integral_zero, zero_sub]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ =>
      integral_congr_ae ((he i j).symm.mul (ae_eq_refl (cellPartial j φ))))
  · intro φ hφ
    simp [h φ hφ]

/-- The regularizations see only periodic tests, so the divergence
contribution is zero for every particle law. -/
theorem DivergenceFreeKernel.particle_divergence {N : ℕ} (h : DivergenceFreeKernel κ)
    (μ : Measure (ℝ × (Fin N → Cell d))) : kernelParticleDivergence μ κ = 0 := by
  have hz (n) (x : Cell d) : regularizedAction (kernelDiv κ) () n x = 0 := by
    apply h
    exact periodized_smooth
      ((smallBump (Cell d) n).contDiff_normed.comp (contDiff_const.sub contDiff_id))
      (((smallBump (Cell d) n).hasCompactSupport_normed (μ := volume)).comp_homeomorph
        (Homeomorph.subLeft x))
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold particleAction
  simp only [pairRow, hz, mul_zero, integral_zero, Finset.sum_const_zero, zero_div]
  exact Filter.Tendsto.limUnder_eq tendsto_const_nhds

end JabinWang
