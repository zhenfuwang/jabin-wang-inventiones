import JabinWang.SkewPotential

/-!
# Bounded Hamiltonians on the phase torus

Write the position coordinates first and the momentum coordinates second.
The potential of the transport field is the symplectic matrix times H.
The resulting distribution is defined even when H has no function-valued
derivatives. Both signs in Hamilton's equations are checked on tests.
-/

namespace JabinWang
open MeasureTheory Set Finset
open scoped ENNReal

variable {n : ℕ} {H : Cell (n + n) → ℝ}

noncomputable def phasePosition (i : Fin n) : Fin (n + n) := finSumFinEquiv (Sum.inl i)

noncomputable def phaseMomentum (i : Fin n) : Fin (n + n) := finSumFinEquiv (Sum.inr i)

private def symplecticBlock : Fin n ⊕ Fin n → Fin n ⊕ Fin n → ℝ
  | .inl i, .inr j => if i = j then 1 else 0
  | .inr i, .inl j => if i = j then -1 else 0
  | _, _ => 0

noncomputable def symplecticEntry (i j : Fin (n + n)) : ℝ :=
  symplecticBlock (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)

theorem symplectic_skew (i j : Fin (n + n)) : symplecticEntry i j = -symplecticEntry j i := by
  unfold symplecticEntry
  cases (finSumFinEquiv (m := n) (n := n)).symm i <;>
    cases (finSumFinEquiv (m := n) (n := n)).symm j <;>
    simp [symplecticBlock, eq_comm] <;> split <;> simp

theorem symplectic_bound (i j : Fin (n + n)) : |symplecticEntry i j| ≤ 1 := by
  unfold symplecticEntry
  cases (finSumFinEquiv (m := n) (n := n)).symm i <;>
    cases (finSumFinEquiv (m := n) (n := n)).symm j <;> simp [symplecticBlock] <;>
    split <;> norm_num

noncomputable def hamiltonianMatrix (H : Cell (n + n) → ℝ)
    (i j : Fin (n + n)) (x : Cell (n + n)) := symplecticEntry i j * H x

noncomputable def hamiltonianKernel (H : Cell (n + n) → ℝ) : KernelDistribution (n + n) :=
  potentialKernel (hamiltonianMatrix H)

theorem hamiltonian_position (H φ : Cell (n + n) → ℝ) (i : Fin n) :
    hamiltonianKernel H (phasePosition i) φ =
      -(∫ x, H x * cellPartial (phaseMomentum i) φ x ∂torusVolume (n + n)) := by
  unfold hamiltonianKernel potentialKernel
  rw [← Equiv.sum_comp (finSumFinEquiv (m := n) (n := n)), Fintype.sum_sum_type]
  simp only [hamiltonianMatrix, symplecticEntry, phasePosition, phaseMomentum,
    Equiv.symm_apply_apply, symplecticBlock]
  simp [ite_mul]
  rw [sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem hamiltonian_momentum (H φ : Cell (n + n) → ℝ) (i : Fin n) :
    hamiltonianKernel H (phaseMomentum i) φ =
      ∫ x, H x * cellPartial (phasePosition i) φ x ∂torusVolume (n + n) := by
  unfold hamiltonianKernel potentialKernel
  rw [← Equiv.sum_comp (finSumFinEquiv (m := n) (n := n)), Fintype.sum_sum_type]
  simp only [hamiltonianMatrix, symplecticEntry, phasePosition, phaseMomentum,
    Equiv.symm_apply_apply, symplecticBlock]
  simp [ite_mul]
  rw [sum_eq_single i]
  · simp [integral_neg]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem hamiltonian_divergence (H : Cell (n + n) → ℝ) :
    DivergenceFreeKernel (hamiltonianKernel H) := by
  apply (potentialKernel_isPotential _).divergenceFree
  intro i j
  refine ae_of_all _ fun x => ?_
  rw [hamiltonianMatrix, hamiltonianMatrix, symplectic_skew i j, neg_mul]

theorem hamiltonian_size (h : MemLp H ∞ (torusVolume (n + n))) :
    PotentialSize (hamiltonianKernel H) (eLpNorm H ∞ (torusVolume (n + n))).toReal := by
  refine (potentialKernel_isPotential _).size_of_ae ENNReal.toReal_nonneg
    (fun _ _ => aemeasurable_const.mul h.aemeasurable) ?_
  intro i j
  filter_upwards [cell_linf_bound h] with x hx
  rw [hamiltonianMatrix, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (symplectic_bound i j)).trans hx

theorem hamiltonian_norm (h : MemLp H ∞ (torusVolume (n + n))) :
    kernelNorm (hamiltonianKernel H) ≤ (eLpNorm H ∞ (torusVolume (n + n))).toReal :=
  (hamiltonian_divergence H).norm_eq.trans_le (hamiltonian_size h).norm_le

end JabinWang
