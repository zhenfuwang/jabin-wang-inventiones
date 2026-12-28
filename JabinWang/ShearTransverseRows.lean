import JabinWang.ShearTransverseBounds
import JabinWang.DivergenceBudget

/-!
# Transverse particle actions without a density gradient
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Concentration EnergyTest
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear

open Green

variable {m N : ℕ} {T σ θ s t A B C D : ℝ} {g u : Cell m → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {F H : Cell (m+1) → E} {f : Cell (m+1) → ℝ}
  {κ τ : KernelDistribution (m+1)} {K : Fin m → Cell (m+1) → ℝ}
  {p : State N m → ℝ} {ρ : ℝ → State N m → ℝ} {w : Fin N → Slab N m → E}
  {η : ℝ → ℝ} {μ : Measure (Slab N m)}

def transverseRow (K : Fin m → Cell (m+1) → ℝ) (i : Fin N) (j : Fin m) (z : Slab N m) :=
  (∑ l ∈ Finset.univ.erase i, K j (z.2 i - z.2 l)) / N

theorem TransverseKernel.row_bound (h : TransverseKernel κ K B) (i : Fin N) (j : Fin m)
    (z : Slab N m) : |transverseRow K i j z| ≤ B :=
  erased_mean_abs_le h.nonneg fun _ _ => h.bound j _

theorem TransverseKernel.row_measurable (h : TransverseKernel κ K B) (i : Fin N) (j : Fin m) :
    Measurable (transverseRow K i j) := by
  have hm := (h.density j).measurable
  unfold transverseRow
  fun_prop

/-- Absolute continuity of displacements for distinct labels suffices.
The test weight may be any integrable function. -/
theorem TransverseKernel.row_action (h : TransverseKernel κ K B) (ha : RelativeAC μ)
    {b : Slab N m → ℝ} (hb : Integrable b μ) (i : Fin N) (j : Fin m) :
    Integrable (fun z => b z * transverseRow K i j z) μ ∧
      particleAction μ κ j.succ i b = ∫ z, b z * transverseRow K i j z ∂μ := by
  have hd := h.density j
  refine ⟨hb.mul_of_top_left (memLp_top_of_bound (h.row_measurable i j).aestronglyMeasurable B
    (ae_of_all _ (h.row_bound i j))), ?_⟩
  have he : particleAction μ κ j.succ i b = pairRow μ i b (K j) := by
    unfold particleAction
    simp only [regularizedAction_of_function hd.action hd.measurable hd.periodic (h.bound j)]
    exact (pairRow_tendsto_offDiagonal ha i hb hd.measurable (h.bound j)).limUnder_eq
  have hi (l : Fin N) (_ : l ∈ Finset.univ.erase i) :
      Integrable (fun z => b z * K j (z.2 i - z.2 l)) μ := by
    have hm : Measurable (fun z : Slab N m => z.2 i - z.2 l) := by fun_prop
    exact hb.mul_of_top_left (memLp_top_of_bound (hd.measurable.comp hm).aestronglyMeasurable B
      (ae_of_all _ fun _ => h.bound _ _))
  rw [he,pairRow,← integral_finset_sum _ hi,← integral_div]
  simp only [transverseRow,← Finset.mul_sum,mul_div_assoc]

theorem action_zero_weight (μ : Measure (Slab N m)) (κ : KernelDistribution (m+1))
    (i : Fin N) (j : Fin (m+1)) :
    particleAction μ κ j i (fun _ => 0) = 0 := by
  apply Tendsto.limUnder_eq
  simp [pairRow]

end Shear

end

end JabinWang
