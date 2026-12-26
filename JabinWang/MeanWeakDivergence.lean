import JabinWang.MeanVelocity
import JabinWang.ConvolutionTest

/-!
# Weak divergence of the mean velocity

On a Sobolev slice the potential formula gives integrable velocity
components and an integrable divergence. Transferring the derivatives
to the translated test cancels the matrix contribution by zero double
divergence. Only the bounded vector potential contributes to the trace.
-/

namespace JabinWang
open MeasureTheory Finset
open scoped RealInnerProductSpace

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ}
  {U : Fin d → Cell d → ℝ} {K q M : ℝ} {P : ℝ → InteractionFields (Cell d) d}
  {r : ℝ → Cell d → ℝ} {ψ : Cell d → ℝ}

private theorem mean_component (he : Orthonormal ℝ e) (i : Fin d) (x : Cell d) :
    ⟪meanVelocity W U r P e q x, e i⟫ =
      (∫ y, U i y * r q (x - y) ∂torusVolume d) +
      ∑ j, ∫ y, W i j y * (P q).grad j (x - y) ∂torusVolume d := by
  simp [meanVelocity, sum_inner, real_inner_smul_left, orthonormal_iff_ite.mp he]

/-- Each component of the velocity and the divergence are integrable on
the cell under the spatial Sobolev assumptions. -/
theorem KernelSplit.mean_slice_integrable (hk : KernelSplit κ W U K)
    (hr : SpatialSobolev (r q) (P q) M) (he : Orthonormal ℝ e) :
    (∀ i, Integrable (fun x => ⟪meanVelocity W U r P e q x, e i⟫) (torusVolume d)) ∧
      Integrable (meanDivergence U P q) (torusVolume d) := by
  constructor
  · intro i
    simp only [mean_component he]
    exact (hr.density.conv_integrable (hk.vector_meas i) (hk.vector_bound i)).add
      (integrable_finset_sum univ fun j _ =>
        (hr.grad j).conv_integrable (hk.matrix_meas i j) (hk.matrix_bound i j))
  · exact integrable_finset_sum univ fun i _ =>
      (hr.grad i).conv_integrable (hk.vector_meas i) (hk.vector_bound i)

/-- After moving the gradient of the density to the test, the two
derivatives of each translated test give the double divergence of W. -/
private theorem matrix_divergence_pair (hk : KernelSplit κ W U K)
    (hr : SpatialSobolev (r q) (P q) M) (hψ : PeriodicTest ψ) :
    (∑ i, ∑ j, ∫ x, (∫ y, W i j y * (P q).grad j (x - y) ∂torusVolume d) *
      cellPartial i ψ x ∂torusVolume d) = 0 := by
  let G := fun i j (x : Cell d) => r q x *
    ∫ y, W i j y * cellPartial j (cellPartial i ψ) (x + y) ∂torusVolume d
  have hi (i j) (_ : j ∈ univ) : Integrable (G i j) (torusVolume d) :=
    hr.density.adjoint_integrable (hk.matrix_meas i j) (hk.matrix_bound i j)
      ((hψ.partial i).partial j)
  have hz (x : Cell d) : ∑ i, ∑ j, G i j x = 0 := by
    have hx := hk.double _ (hψ.shift x)
    simp only [cellPartial_shift] at hx
    simp_rw [add_comm _ x] at hx
    simp only [G, ← Finset.mul_sum, hx, mul_zero]
  calc
    _ = -(∑ i, ∑ j, ∫ x, G i j x ∂torusVolume d) := by
      simp only [← Finset.sum_neg_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      exact hr.conv_grad_pair (hk.matrix_meas i j) (hk.matrix_bound i j) j (hψ.partial i)
    _ = -(∫ x, ∑ i, ∑ j, G i j x ∂torusVolume d) := by
      rw [integral_finset_sum univ (fun i _ => integrable_finset_sum univ (hi i))]
      simp_rw [integral_finset_sum univ (hi _)]
    _ = 0 := by simp only [hz, integral_zero, neg_zero]

/-- On each Sobolev slice the scalar formula for the divergence is the
distributional divergence of the vector formula for the mean velocity. -/
theorem KernelSplit.mean_weak_divergence (hk : KernelSplit κ W U K)
    (hr : SpatialSobolev (r q) (P q) M) (he : Orthonormal ℝ e) (hψ : PeriodicTest ψ) :
    (∫ x, meanDivergence U P q x * ψ x ∂torusVolume d) =
      -(∑ i, ∫ x, ⟪meanVelocity W U r P e q x, e i⟫ * cellPartial i ψ x ∂torusVolume d) := by
  have hi (i j : Fin d) (_ : j ∈ univ) := (hψ.partial i).integrable_mul_right
    ((hr.grad j).conv_integrable (hk.matrix_meas i j) (hk.matrix_bound i j))
  have hv (i : Fin d) :
      (∫ x, ⟪meanVelocity W U r P e q x, e i⟫ * cellPartial i ψ x ∂torusVolume d) =
        -(∫ x, (∫ y, U i y * (P q).grad i (x - y) ∂torusVolume d) * ψ x ∂torusVolume d) +
        ∑ j, ∫ x, (∫ y, W i j y * (P q).grad j (x - y) ∂torusVolume d) *
          cellPartial i ψ x ∂torusVolume d := by
    simp only [mean_component he, add_mul, Finset.sum_mul]
    have hu := (hψ.partial i).integrable_mul_right
      (hr.density.conv_integrable (hk.vector_meas i) (hk.vector_bound i))
    rw [integral_add hu (integrable_finset_sum univ (hi i)), integral_finset_sum univ (hi i),
      hr.density.conv_pair (hk.vector_meas i) (hk.vector_bound i) (hψ.partial i),
      hr.conv_grad_pair (hk.vector_meas i) (hk.vector_bound i) i hψ, neg_neg]
  simp only [meanDivergence, Finset.sum_mul, hv, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, matrix_divergence_pair hk hr hψ, add_zero, neg_neg]
  exact integral_finset_sum univ fun i _ =>
    hψ.integrable_mul_right ((hr.grad i).conv_integrable (hk.vector_meas i) (hk.vector_bound i))

end JabinWang
