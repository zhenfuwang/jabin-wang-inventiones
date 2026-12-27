import JabinWang.StripKernel
import JabinWang.CollisionSize
import JabinWang.HamiltonianKernel
import Checks.LineNorm

/-!
# A discontinuous Hamiltonian with exactly two collision interfaces

The strip is the lower half of the cell. Its horizontal velocity is
the difference of the line measures at heights 0 and 1/2. The centered
indicator potential attains the negative Sobolev norm.
-/

namespace JabinWang.Checks.StripCollision
open MeasureTheory Filter Set Real
open scoped ENNReal Topology

noncomputable def M : Fin 2 → Fin 2 → Cell 2 → ℝ := fun i j _ =>
  symplecticEntry (n := 1) i j

noncomputable def level : Cell 2 → ℝ := stripLevel 1 (1 / 2)

noncomputable def H : Cell 2 → ℝ := {x | level x ≤ 0}.indicator (fun _ => 1)

noncomputable def K := collisionKernel M level

theorem skew : SkewOnCell M := fun i j => ae_of_all _ fun _ => symplectic_skew (n := 1) i j

theorem level_integrable : Integrable level (torusVolume 2) := stripLevel_integrable _ _

theorem bounded : MemLp H ∞ (torusVolume 2) := by
  have hm : Measurable level := (measurable_pi_apply 1).sub_const _
  refine memLp_top_of_bound (measurable_const.indicator
    (measurableSet_le hm measurable_const)).aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
  by_cases hx : level x ≤ 0 <;> simp [H, hx]

theorem hamiltonian : K = hamiltonianKernel (n := 1) H := by
  have he : collisionMatrix M level = hamiltonianMatrix (n := 1) H := by
    funext i j x
    by_cases hx : level x ≤ 0 <;> simp [collisionMatrix, M, H, hamiltonianMatrix, hx]
  exact congrArg potentialKernel he

theorem divergence : DivergenceFreeKernel K := collision_divergence skew level

theorem size : PotentialSize K (1 / 2) :=
  collision_constant_size level_integrable.aemeasurable zero_le_one (symplectic_bound (n := 1))

theorem mem : NegSobolev K := ⟨_, size⟩

theorem action (i : Fin 2) {φ : Cell 2 → ℝ} (hφ : PeriodicTest φ) :
    K i φ = symplecticEntry (n := 1) i 1 *
      ∫ y, φ ((1 : Fin 2).insertNth (α := fun _ => ℝ) 0 y) -
        φ ((1 : Fin 2).insertNth (α := fun _ => ℝ) (1 / 2) y) ∂torusVolume 1 :=
  collision_strip_test (n := 1) (a := 1 / 2) (by constructor <;> norm_num)
    (symplecticEntry (n := 1)) i 1 hφ

theorem peak_action (n : ℕ) : K 0 (fun x => linePeak x ^ (n + 1)) = 1 := by
  have h : symplecticEntry (n := 1) 0 1 = 1 := by rfl
  rw [action _ (linePeak_test (n + 1)), h]
  simp [linePeak]

theorem kernel_norm : kernelNorm K = 1 / 2 := by
  rw [divergence.norm_eq]
  refine le_antisymm size.norm_le ?_
  have h := (mem.test_bound 0 (linePeak_test (0 + 1))).trans
    (mul_le_mul_of_nonneg_left (linePeak_variation _) (negativeNorm_nonneg _))
  rw [peak_action, abs_one] at h
  linarith only [h]

theorem no_density :
    ¬ ∃ g : Cell 2 → ℝ, Integrable g (torusVolume 2) ∧
      ∀ φ, PeriodicTest φ → K 0 φ = ∫ x, g x * φ x ∂torusVolume 2 := by
  rintro ⟨g, hg, he⟩
  have hz := (linePeak_limit hg).comp (tendsto_add_atTop_nat 1)
  exact one_ne_zero (tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hz
    (Eventually.of_forall fun n => (peak_action n).symm.trans (he _ (linePeak_test (n + 1)))))

end JabinWang.Checks.StripCollision
