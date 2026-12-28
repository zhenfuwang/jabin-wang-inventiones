import JabinWang.DiagonalPotential
import JabinWang.PairAction
import JabinWang.ReflectedSobolev

/-!
# Mean and empirical action of an individual divergence potential
-/

namespace JabinWang

open MeasureTheory Filter Finset
open scoped ENNReal Topology

variable {d N : ℕ} {ι : Type*} [Fintype ι] {A : CellAction d ι} {B : ℝ}
  {V : ι → Fin d → Cell d → ℝ}

namespace DiagonalPotential

theorem convolution {r : Cell d → ℝ} {g : Fin d → Cell d → ℝ}
    (h : DiagonalPotential A V B) (hr : TorusW11 r g) (a : ι) (x : Cell d) :
    kernelConvolution A a r x = ∑ j, ∫ y, V a j y * g j (x-y) ∂torusVolume d := by
  have hu (j) : MemLp (V a j) ∞ (torusVolume d) :=
    memLp_top_of_bound (h.measurable a j).aestronglyMeasurable B (ae_of_all _ (h.entry a j))
  rw [hr.convolution_eq,sobolevAction,((hr.reflect x).by_parts hu (h.action a)).limUnder_eq]
  simp only [mul_neg,integral_neg,Finset.sum_neg_distrib,neg_neg]

/-- There is no separate bound on the divergence of the action here.
Only the displacement law and the derivatives of the weight enter. -/
theorem empirical {μ : Measure (ℝ × (Fin N → Cell d))}
    {b : ℝ × (Fin N → Cell d) → ℝ} {H : Fin d → ℝ × (Fin N → Cell d) → ℝ}
    (h : DiagonalPotential A V B) (hac : RelativeAC μ) (a : ι) (i : Fin N)
    (hb : Integrable b μ) (hH : ∀ j, Integrable (H j) μ)
    (hw : ∀ l, i ≠ l → ∀ j, RelativeCoordinate μ i l j b (H j)) :
    particleAction μ A a i b = -(∑ j, ∫ z, H j z * particleRow (V a j) i z ∂μ) := by
  have hu (j) := pairRow_tendsto hac i (hH j) (h.measurable a j)
    (h.entry a j) (h.zero a j)
  refine Tendsto.limUnder_eq ?_
  apply (tendsto_finset_sum _ fun j _ => hu j).neg.congr'
  filter_upwards with n
  have hz : PeriodicTest (fun _ : Cell d => (0 : ℝ)) := ⟨contDiff_const,fun _ _ => rfl⟩
  have hp := pairRow_parts i hb hz (fun j => smoothSeq_potential (h.measurable a j)
    (h.periodic a j) (h.entry a j) n) hw
  simp only [funext (regularizedAction_of_potential (h.action a)
    (h.measurable a) (h.periodic a) (h.entry a) n)]
  simpa [pairRow] using hp.symm

end DiagonalPotential
end JabinWang
