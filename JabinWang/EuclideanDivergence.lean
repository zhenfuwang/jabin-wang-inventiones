import JabinWang.CenteredFrobenius
import JabinWang.SplitNorms

/-!
# A centered velocity bounded by twice the Euclidean potential size
-/

namespace JabinWang
open MeasureTheory Filter Finset
open scoped ENNReal Topology

variable {d : ℕ} {ι : Type*} [Fintype ι] {P : CellAction d ι}
  {V : ι → Fin d → Cell d → ℝ} {A B : ℝ} {κ : KernelDistribution d}

theorem FrobeniusPotential.centered_divergence
    {V : Unit → Fin d → Cell d → ℝ} (h : FrobeniusPotential (kernelDiv κ) V B) :
    ∃ U, KernelSplit (functionKernel U) 0 U (2 * B) ∧
      (∀ φ, PeriodicTest φ → kernelDiv κ () φ = kernelDiv (functionKernel U) () φ) ∧
      GradientSize U (2 * B) := by
  let m := fun a j => ∫ x, V a j x ∂torusVolume d
  have hv (a j) : MemLp (V a j) 2 (torusVolume d) :=
    MemLp.of_bound (h.measurable a j).aestronglyMeasurable B (ae_of_all _ (h.entry a j))
  have hi (a j) := (hv a j).integrable (by norm_num)
  have hb : 0 ≤ 2 * B := mul_nonneg zero_le_two h.nonneg
  have hu (x) : ∑ j, (V () j x - m () j) ^ 2 ≤ (2 * B) ^ 2 :=
    centered_square_bound (hv ()) (fun y => by simpa using h.bound y) x
  have hs (j : Fin d) := by
    letI : Nonempty (Fin d) := ⟨j⟩
    have hx (x) : |V () j x - m () j| ≤ 2 * B := by
      refine le_of_sq_le_sq ?_ hb
      rw [sq_abs]
      exact (single_le_sum (f := fun i => (V () i x - m () i) ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ j)).trans (hu x)
    exact periodic_zero_version hb ((h.measurable () j).sub_const (m () j))
      (fun b x => congrArg (· - m () j) (h.periodic () j b x)) (ae_of_all _ hx)
  choose U hm hp hh hz he using hs
  refine ⟨U,⟨fun _ _ => measurable_const,fun _ _ _ _ => rfl,fun _ _ _ => by simpa using hb,
    fun _ _ => rfl,hm,hp,hh,hz,?_,?_,fun _ _ => rfl⟩,?_,hb,?_⟩
  · intro j
    rw [integral_congr_ae (he j),integral_sub (hi () j) (integrable_const _),
      integral_const,measureReal_univ_eq_one,one_smul]
    exact sub_self _
  · intro j φ _
    simp [functionKernel]
  · intro φ hφ
    rw [h.action.sub_const hi m () φ hφ]
    exact congrArg Neg.neg (sum_congr rfl fun j _ => integral_congr_ae
      ((he j).symm.mul (ae_eq_refl (cellPartial j φ))))
  · filter_upwards [ae_all_iff.mpr he] with x hx
    simpa only [hx] using hu x
end JabinWang
