import JabinWang.DivergenceRepresentative
import JabinWang.KernelAddition

/-!
# Reconstructing a kernel split with a prescribed centered velocity
-/

namespace JabinWang
open MeasureTheory Filter Finset
open scoped ENNReal Topology

variable {d : ℕ} {ι : Type*} [Fintype ι] {P : CellAction d ι}
  {V : ι → Fin d → Cell d → ℝ} {A B : ℝ} {κ : KernelDistribution d}

namespace KernelSplit

variable {U : Fin d → Cell d → ℝ}

theorem centered_size (h : KernelSplit (functionKernel U) 0 U B) (hB : 0 ≤ B) :
    PotentialSize (functionKernel U) B := by
  choose V hm hp hb ht using fun i =>
    exists_periodic_primitive hB (h.vector_meas i) (h.vector_per i) (h.vector_bound i) (h.mean_zero i)
  exact ⟨hB,V,ht,fun i j => ⟨hm i j,hp i j,ae_of_all _ (hb i j)⟩⟩

theorem assemble (hu : KernelSplit (functionKernel U) 0 U B)
    (he : ∀ φ, PeriodicTest φ → kernelDiv κ () φ = kernelDiv (functionKernel U) () φ)
    (hs : PotentialSize (κ - functionKernel U) A) (hl : B ≤ A) :
    ∃ W, KernelSplit κ W U A := by
  have hz : DivergenceFreeKernel (κ - functionKernel U) := by
    intro φ hφ
    have hh := he φ hφ
    simp only [kernelDiv,Pi.sub_apply,Finset.sum_sub_distrib] at hh ⊢
    linarith only [hh]
  obtain ⟨W,hw⟩ := hz.split hs
  refine ⟨W,hw.matrix_meas,hw.matrix_per,hw.matrix_bound,hw.matrix_zero,
    hu.vector_meas,hu.vector_per,fun j x => (hu.vector_bound j x).trans hl,
    hu.vector_zero,hu.mean_zero,?_,fun φ hφ => (he φ hφ).trans (hu.divergence φ hφ)⟩
  intro i φ hφ
  have h := hw.action i φ hφ
  simp only [Pi.sub_apply,Pi.zero_apply,zero_mul,integral_zero,functionKernel] at h
  linarith only [h]

end KernelSplit
end JabinWang
