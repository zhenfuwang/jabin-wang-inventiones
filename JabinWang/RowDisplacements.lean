import JabinWang.DisplacementTest
import JabinWang.KernelFields

/-!
# Off-diagonal actions on a fixed family of Sobolev tests

The same functions of the relative position work for every admissible
kernel. In particular, no choice of a potential for an approximating
kernel enters the tests.
-/

namespace JabinWang
open MeasureTheory Finset Filter
open scoped Topology

variable {N d : ℕ} {μ : Measure (ℝ × (Fin N → Cell d))}
  {i : Fin N} {b : ℝ × (Fin N → Cell d) → ℝ}
  {H : Fin d → ℝ × (Fin N → Cell d) → ℝ}
  {P : Fin N → Cell d → ℝ} {G : Fin N → Fin d → Cell d → ℝ}
  {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ}
  {U : Fin d → Cell d → ℝ} {B : ℝ}

/-- The density and its derivatives are needed only off the diagonal. -/
def RowDisplacements (μ : Measure (ℝ × (Fin N → Cell d))) (i : Fin N)
    (b : ℝ × (Fin N → Cell d) → ℝ) (H : Fin d → ℝ × (Fin N → Cell d) → ℝ)
    (P : Fin N → Cell d → ℝ) (G : Fin N → Fin d → Cell d → ℝ) : Prop :=
  ∀ l, i ≠ l → DisplacementTest μ (fun z => z.2 i - z.2 l) b H (P l) (G l)

theorem RelativeAC.displacements (ha : RelativeAC μ) (i : Fin N) (hb : Integrable b μ)
    (hH : ∀ j, Integrable (H j) μ)
    (hw : ∀ l, i ≠ l → ∀ j, RelativeCoordinate μ i l j b (H j)) :
    ∃ P G, RowDisplacements μ i b H P G := by
  have hex (l) (hil : i ≠ l) :
      ∃ p g, DisplacementTest μ (fun z => z.2 i - z.2 l) b H p g :=
    exists_displacementTest (by fun_prop) (ha i l hil) hb hH (hw l hil)
  choose! P G h using hex
  exact ⟨P, G, h⟩

namespace RowDisplacements

theorem kernel (h : RowDisplacements μ i b H P G)
    (ha : RelativeAC μ) (hb : Integrable b μ) (hH : ∀ j, Integrable (H j) μ)
    (hw : ∀ l, i ≠ l → ∀ j, RelativeCoordinate μ i l j b (H j))
    (hk : KernelSplit κ W U B) (a : Fin d) :
    particleAction μ κ a i b = (∑ l ∈ univ.erase i, sobolevAction κ a (P l)) / N := by
  rw [hk.particleAction_eq ha a i hb hH hw,
    ← pairRow_eq i hb (hk.vector_meas a) (hk.vector_bound a) (hk.vector_zero a)]
  simp_rw [fun j => (pairRow_eq i (hH j) (hk.matrix_meas a j)
    (hk.matrix_bound a j) (hk.matrix_zero a j)).symm]
  unfold pairRow
  rw [← sum_div, ← sub_div, sum_comm (s := univ), ← sum_sub_distrib]
  exact congrArg (· / (N : ℝ)) (sum_congr rfl fun l hl =>
    ((h l (mem_erase.mp hl).1.symm).kernel hk a).symm)

theorem divergence (h : RowDisplacements μ i b H P G)
    (ha : RelativeAC μ) (hb : Integrable b μ) (hH : ∀ j, Integrable (H j) μ)
    (hw : ∀ l, i ≠ l → ∀ j, RelativeCoordinate μ i l j b (H j))
    (hk : KernelSplit κ W U B) :
    particleAction μ (kernelDiv κ) () i b =
      (∑ l ∈ univ.erase i, sobolevAction (kernelDiv κ) () (P l)) / N := by
  rw [hk.divAction_eq ha i hb hH hw]
  simp_rw [fun j => (pairRow_eq i (hH j) (hk.vector_meas j)
    (hk.vector_bound j) (hk.vector_zero j)).symm]
  unfold pairRow
  rw [← sum_div, ← neg_div, sum_comm, ← sum_neg_distrib]
  exact congrArg (· / (N : ℝ)) (sum_congr rfl fun l hl =>
    ((h l (mem_erase.mp hl).1.symm).divergence hk).symm)

theorem convergence {ι : Type*} {A : CellAction d ι} {F : ℕ → CellAction d ι}
    (h : RowDisplacements μ i b H P G) (hc : BoundedActionConvergence F A) (a : ι) :
    Tendsto (fun n => (∑ l ∈ univ.erase i, sobolevAction (F n) a (P l)) / N) atTop
      (𝓝 ((∑ l ∈ univ.erase i, sobolevAction A a (P l)) / N)) :=
  (tendsto_finset_sum _ fun l hl =>
    hc.sobolev (h l (mem_erase.mp hl).1.symm).toTorusW11 a).div_const _

end RowDisplacements
end JabinWang
