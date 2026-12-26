import JabinWang.ReflectedSobolev
import JabinWang.CanonicalRegularization

/-!
# Stability and bounds for the reference velocity

The convolution limit holds at every position on each Sobolev slice.
The bound uses the negative norm, so a single integrable majorant can
be used even when the smooth approximations grow in absolute value.
-/

namespace JabinWang
open MeasureTheory Filter Finset
open scoped Topology RealInnerProductSpace

variable {d : ℕ} {ι : Type*} {A : CellAction d ι} {p : Cell d → ℝ} {M : ℝ}
  {κ : KernelDistribution d} {L : ℕ → Fin d → Cell d → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {r : ℝ → Cell d → ℝ} {q : ℝ}

theorem SpatialSobolev.w11 {D : InteractionFields (Cell d) d} (h : SpatialSobolev p D M) :
    TorusW11 p D.grad :=
  ⟨h.density.periodic, h.density.first.1, fun j => (h.grad j).periodic,
    fun j => (h.grad j).first.1, fun j => (torusPartial_iff h.density (h.grad j)).mpr (h.weak.1 j)⟩

theorem TorusSobolev.convolution_bound (h : TorusSobolev p M) (ha : NegSobolev A)
    (a : ι) (x : Cell d) :
    |kernelConvolution A a p x| ≤ negativeNorm A * (d * sobolevGradientBound d M) := by
  obtain ⟨D, hd⟩ := torusSobolev_iff.mp h
  have hp := hd.w11.reflect x
  rw [hd.w11.convolution_eq]
  apply le_of_tendsto (hp.tendsto ha a).abs
  refine Eventually.of_forall fun n => (ha.test_bound a (hp.test n)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (negativeNorm_nonneg A)
  have hb (j) : ∀ᵐ y ∂volume, ‖-D.grad j (x - y)‖ ≤ sobolevGradientBound d M := by
    simpa only [norm_neg] using
      (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae (hd.gradient j)
  refine (sum_le_sum (s := univ) (g := fun _ => sobolevGradientBound d M)
    fun j _ => ?_).trans_eq (by simp)
  rw [hp.test_grad]
  have ht := (smoothSeq_torus_L1 (hp.local_grad j)).terms n
  refine (integral_mono ((ht.integrable le_rfl).norm) (integrable_const (sobolevGradientBound d M))
    (fun y => smoothSeq_bound_of_ae (sobolevGradientBound_nonneg d M) (hb j) n y)).trans_eq ?_
  simp

theorem SmoothKernelApproximation.convolution (h : SmoothKernelApproximation L κ)
    (hp : TorusSobolev p M) (j : Fin d) (x : Cell d) :
    Tendsto (fun n => ∫ y, L n j y * p (x - y) ∂torusVolume d) atTop
      (𝓝 (kernelConvolution κ j p x)) := by
  obtain ⟨_, hd⟩ := torusSobolev_iff.mp hp
  exact (h.convergence.kernel.convolution hd.w11 j x).congr' (Eventually.of_forall fun n =>
    (((integrableKernel_of_smooth (h.smooth n)).density j).convolution hp x).2)

theorem SmoothKernelApproximation.convolution_bound (h : SmoothKernelApproximation L κ) (M : ℝ) :
    ∃ B, ∀ n p, TorusSobolev p M → ∀ j x,
      |∫ y, L n j y * p (x - y) ∂torusVolume d| ≤ B := by
  obtain ⟨C, hb⟩ := h.convergence.kernel.bounded
  refine ⟨C * (d * sobolevGradientBound d M), fun n p hp j x => ?_⟩
  rw [← (((integrableKernel_of_smooth (h.smooth n)).density j).convolution hp x).2]
  exact (hp.convolution_bound (h.convergence.terms n).1 j x).trans
    (mul_le_mul_of_nonneg_right (hb n)
      (mul_nonneg (Nat.cast_nonneg _) (sobolevGradientBound_nonneg _ _)))

theorem functionVelocity_coordinate (he : Orthonormal ℝ e) (K : Fin d → Cell d → ℝ)
    (F : Cell d → E) (r : ℝ → Cell d → ℝ) (q : ℝ) (j : Fin d) (x : Cell d) :
    functionVelocity K F r e q j x =
      ⟪F x, e j⟫ + ∫ y, K j y * r q (x - y) ∂torusVolume d := by
  simp [functionVelocity, inner_add_left, sum_inner, real_inner_smul_left, orthonormal_iff_ite.mp he]

theorem SmoothKernelApproximation.velocity (h : SmoothKernelApproximation L κ)
    (hr : TorusSobolev (r q) M) (he : Orthonormal ℝ e) (j : Fin d) (x : Cell d) :
    Tendsto (fun n => functionVelocity (L n) F r e q j x) atTop
      (𝓝 (torusVelocity κ F r e q j x)) := by
  simp only [functionVelocity_coordinate he, torusVelocity, inner_add_left, sum_inner,
    real_inner_smul_left, orthonormal_iff_ite.mp he]
  simpa using (h.convolution hr j x).const_add ⟪F x, e j⟫

end JabinWang
