import JabinWang.ReflectedSobolev
import JabinWang.KernelDecomposition

/-!
# Both split convolution formulas on W1,1 slices
-/

namespace JabinWang

open MeasureTheory Filter Set
open Finset
open scoped RealInnerProductSpace Topology

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {u : Fin N → ℝ × (Fin N → Cell d) → E}
  {μ : Measure (ℝ × (Fin N → Cell d))} {i l : Fin N}
  {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ}
  {U : Fin d → Cell d → ℝ} {K B G c : ℝ}
  {b ψ r : Cell d → ℝ} {g : Fin d → Cell d → ℝ}

open scoped ENNReal

theorem KernelSplit.w11_velocity (h : KernelSplit κ W U K)
    (hr : TorusW11 r g) (i : Fin d) (x : Cell d) :
    kernelConvolution κ i r x =
      (∫ y, U i y * r (x-y) ∂torusVolume d) +
        ∑ j, ∫ y, W i j y * g j (x-y) ∂torusVolume d := by
  let q (y : Cell d) := r (x-y)
  let G (j : Fin d) (y : Cell d) := -g j (x-y)
  have hp : TorusW11 q G := hr.reflect x
  have hu : MemLp (U i) ∞ (torusVolume d) :=
    memLp_top_of_bound (h.vector_meas i).aestronglyMeasurable K
      (ae_of_all _ (h.vector_bound i))
  have hw (j) : MemLp (W i j) ∞ (torusVolume d) :=
    memLp_top_of_bound (h.matrix_meas i j).aestronglyMeasurable K
      (ae_of_all _ (h.matrix_bound i j))
  have ht := ((smoothSeq_torus_L1 hp.locally_integrable).smul_of_bounded hu).integral
  have hs (j) := ((smoothSeq_torus_L1 (hp.local_grad j)).smul_of_bounded (hw j)).integral
  rw [hr.convolution_eq,sobolevAction]
  have hl := ht.sub (tendsto_finset_sum Finset.univ fun j _ => hs j)
  simp only [smul_eq_mul,Pi.mul_apply] at hl
  have hh : Tendsto (fun n => κ i (smoothSeq volume q n)) atTop
      (𝓝 ((∫ y, U i y * q y ∂torusVolume d) -
        ∑ j, ∫ y, W i j y * G j y ∂torusVolume d)) := by
    refine hl.congr' (Eventually.of_forall fun n => ?_)
    simpa only [hp.test_grad] using (h.action i _ (hp.test n)).symm
  simpa only [q,G,mul_neg,integral_neg,Finset.sum_neg_distrib,sub_neg_eq_add] using hh.limUnder_eq

theorem KernelSplit.w11_divergence (h : KernelSplit κ W U K)
    (hr : TorusW11 r g) (x : Cell d) :
    kernelConvolution (kernelDiv κ) () r x =
      ∑ j, ∫ y, U j y * g j (x-y) ∂torusVolume d := by
  have hu (i) : MemLp (U i) ∞ (torusVolume d) :=
    memLp_top_of_bound (h.vector_meas i).aestronglyMeasurable K
      (ae_of_all _ (h.vector_bound i))
  rw [hr.convolution_eq,sobolevAction,((hr.reflect x).by_parts hu h.divergence).limUnder_eq]
  simp only [mul_neg,integral_neg,Finset.sum_neg_distrib,neg_neg]
end JabinWang
