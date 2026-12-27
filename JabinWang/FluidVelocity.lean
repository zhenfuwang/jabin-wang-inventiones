import JabinWang.FluidCalculus

/-!
# Smooth Biot–Savart inversion with time as a parameter
-/

namespace JabinWang
namespace Fluid

open MeasureTheory Set Filter SquareGreen
open scoped ContDiff Topology

noncomputable section

variable {f g : Scalar} {u : Velocity} {σ t : ℝ} {z : Point}

private def translate (f : Scalar) (p : Point × Cell 2) : ℝ := f (p.1 - (0,p.2))

private theorem translate_smooth (hf : Smooth f) : ContDiff ℝ ∞ (translate f) :=
  hf.1.comp (contDiff_fst.sub (contDiff_const.prodMk contDiff_snd))

private theorem translate_deriv (hf : Smooth f) (z v : Point) (y : Cell 2) :
    fderiv ℝ (translate f) (z,y) (v,0) = translate (D v f) (z,y) := by
  have h := ((translate_smooth hf).differentiable (by simp) (z,y)).hasFDerivAt.comp z
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) z y)
  have he : fderiv ℝ (fun w => f (w - (0,y))) z v =
      fderiv ℝ (translate f) (z,y) (v,0) := by
    rw [show fderiv ℝ (fun w => f (w - (0,y))) z = _ from h.fderiv]
    rfl
  rw [← he]
  simp only [sub_eq_add_neg, fderiv_comp_add_right, translate, D]

/-- Unit circulation. The kernel is fixed while all derivatives act on f. -/
def induced (f : Scalar) : Velocity := fun j => cellAverage (biot 1 j) (translate f)

theorem induced_apply (f : Scalar) (j : Fin 2) (t : ℝ) (x : Cell 2) :
    induced f j (t,x) = ∫ y, biot 1 j y * f (t, x - y) ∂torusVolume 2 := by
  simp [induced, cellAverage, translate, Prod.mk_sub_mk]

theorem induced_flow (hf : Smooth f) (t : ℝ) (j : Fin 2) (x : Cell 2) :
    induced f j (t,x) = flow 1 (fun y => f (t,y)) j x := by
  rw [induced_apply, flow, Inviscid.convolution_flip
    ((biot_integrable 1).density j) (hf.slice t).2]

theorem induced_smooth (hf : Smooth f) (j : Fin 2) : Smooth (induced f j) := by
  refine ⟨cellAverage_smooth ((biot_integrable 1).integrable j) (translate_smooth hf), ?_⟩
  rintro b ⟨s,x⟩
  simp only [Prod.mk_add_mk, add_zero, induced_flow hf, flow_periodic 1 _ j b x]

theorem induced_mean (hf : Smooth f) (j : Fin 2) (t : ℝ) : mean (induced f j) t = 0 := by
  simp only [mean, induced_flow hf, flow_mean 1 (hf.slice t).integrable]

theorem induced_deriv (hf : Smooth f) (v : Point) (j : Fin 2) :
    D v (induced f j) = induced (D v f) j := by
  funext z
  unfold D induced
  rw [cellAverage_direction ((biot_integrable 1).integrable j) (translate_smooth hf)]
  exact integral_congr_ae (ae_of_all _ fun y => congrArg ((biot 1 j y) • ·)
    (translate_deriv hf z v y))

theorem induced_div (hf : Smooth f) : divergence (induced f) = 0 := by
  funext z
  obtain ⟨s,x⟩ := z
  have h := biot_divergence 1 _ ((hf.slice s).reflect x)
  simp only [kernelDiv, Fin.sum_univ_two, functionKernel,
    cellPartial_reflect (hf.slice s), hf.space, mul_neg, integral_neg, neg_add_rev,
    neg_neg] at h
  simp only [divergence, dx, dy, Pi.add_apply, induced_deriv hf, induced_apply, Pi.zero_apply]
  linarith

theorem induced_curl (hf : Smooth f) (t : ℝ) (x : Cell 2) :
    curl (induced f) (t,x) = f (t,x) - mean f t := by
  have h := biot_curl 1 ((hf.slice t).reflect x)
  simp only [curlAction, functionKernel, cellPartial_reflect (hf.slice t), hf.space,
    mul_neg, integral_neg, sub_zero, one_mul, integral_cell_sub (hf.slice t).2 x] at h
  simp only [curl, dx, dy, Pi.sub_apply, induced_deriv hf, induced_apply, mean]
  linarith

end

end Fluid

end JabinWang
