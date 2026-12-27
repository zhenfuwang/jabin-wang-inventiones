import JabinWang.FluidCurlStability
import JabinWang.YoungSquare

/-!
# Controlling kinetic energy differences by enstrophy differences
-/

namespace JabinWang
namespace Fluid

open MeasureTheory Set Filter SquareGreen
open scoped ContDiff Topology

noncomputable section

variable {f g : Scalar} {u : Velocity} {σ t : ℝ} {z : Point}


variable {p q : Scalar} {v : Velocity} {T τ B : ℝ}

/-- The squared L² distance between two velocity fields. -/
def velocityGap (u v : Velocity) (t : ℝ) :=
  ∑ j, squareGap (torusVolume 2) (fun x => u j (t,x)) (fun x => v j (t,x))

def velocityFactor :=
  ∑ j, (∫ x, |biot 1 j x| ∂torusVolume 2) ^ 2

theorem velocityGap_nonneg (u v : Velocity) (t : ℝ) : 0 ≤ velocityGap u v t :=
  Finset.sum_nonneg fun _ _ => squareGap_nonneg _ _ _

theorem velocityFactor_nonneg : 0 ≤ velocityFactor :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem induced_square (hf : Smooth f) (t : ℝ) (j : Fin 2) :
    (∫ x, induced f j (t,x) ^ 2 ∂torusVolume 2) ≤
      (∫ x, |biot 1 j x| ∂torusVolume 2) ^ 2 * ∫ x, f (t,x) ^ 2 ∂torusVolume 2 := by
  have hs : Integrable (fun x => f (t,x) ^ 2) (torusVolume 2) := by
    simpa only [sq,Pi.mul_apply] using ((hf.mul hf).slice t).integrable
  simp_rw [induced_flow hf]
  exact (Inviscid.convolution_square ((biot_integrable 1).density j)
    (hf.slice t).integrable hs).2

/-- The mean mode cancels under equality of the spatial means.
The convolution only requires the first moment of the kernel. -/
theorem SmoothVelocity.velocityGap_le (hu : SmoothVelocity u) (hv : SmoothVelocity v)
    (hd : ∀ x, divergence u (t,x) = 0) (hd' : ∀ x, divergence v (t,x) = 0)
    (hm : ∀ j, mean (u j) t = mean (v j) t) :
    velocityGap u v t ≤ velocityFactor * curlGap u v t := by
  rw [velocityGap,velocityFactor,Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := induced_square (hu.smooth_curl.sub hv.smooth_curl) t j
  rw [induced_sub hu.smooth_curl hv.smooth_curl] at h
  simpa only [squareGap,curlGap,Pi.sub_apply,hu.recover_mean hd,hv.recover_mean hd',hm,
    sub_sub_sub_cancel_right] using h

theorem Equation5.velocityGap_le (he : Equation5 u p τ T) (he' : Equation5 v q σ T)
    (hu : SmoothVelocity u) (hv : SmoothVelocity v) (hp : Smooth p) (hq : Smooth q)
    (hm : initialMean u = initialMean v) (ht : t ∈ Icc 0 T) :
    velocityGap u v t ≤ velocityFactor * curlGap u v t := by
  refine hu.velocityGap_le hv (he t ht).1 (he' t ht).1 (fun j => ?_)
  rw [he.mean_conserved hu hp ht,he'.mean_conserved hv hq ht]
  exact congrFun hm j

end

end Fluid

end JabinWang
