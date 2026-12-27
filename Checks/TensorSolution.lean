import Checks.MovingProduct

/-!
# An explicit family satisfying Definition 2

Lift the one-particle equation without interactions to every tensor
power, including the case of an unbounded, compressible external field.
The exceptional sets are transferred by the coordinate projections.
-/

namespace JabinWang.Checks
open MeasureTheory Set Finset
open scoped RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f : Cell d → ℝ} {e : Fin d → E}
  {r : ℝ → Cell d → ℝ} {t c σ : ℝ}

theorem tensor_equation (hr : SmoothReference r t c)
    (heq : PointwiseReferenceEquation 0 F f r e σ t) (N : ℕ) :
    StrongParticleEquation (tensor N r) F f e σ t := by
  filter_upwards [heq] with s hs
  have hall := ae_all_iff.mpr fun i : Fin N =>
    (measurePreserving_eval (fun _ : Fin N => torusVolume d) i).quasiMeasurePreserving.ae hs
  filter_upwards [hall] with x hx
  have hi (i : Fin N) :
      otherFactors (r s) x i * deriv (fun q => r q (x i)) s =
        σ * (∑ j, jointPartial i j (jointPartial i j (tensor N r s)) x) -
          ((∑ j, ⟪F (x i), e j⟫ * jointPartial i j (tensor N r s) x) + f (x i) * tensor N r s x) := by
    have hxi := hx i
    simp only [Function.eval, kernelDiv, Pi.zero_apply, sum_const_zero, neg_zero, add_zero] at hxi
    have hp (j) := product_partials (hr.slice s) x i j
    rw [hxi]
    simp only [tensor, fun j => (hp j).1, fun j => (hp j).2, ← product_at (r s) x i,
      mul_sub, mul_add, mul_left_comm (otherFactors (r s) x i) σ,
      mul_sum _ _ (otherFactors (r s) x i)]
    simp only [mul_assoc, mul_comm]
  have hl : jointLaplacian (tensor N r s) x =
      ∑ i, ∑ j, jointPartial i j (jointPartial i j (tensor N r s)) x := rfl
  rw [tensor_time hr, hl, sum_congr rfl (fun i _ => hi i)]
  simp only [jointAdvection, jointDiv, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_mul]

/-- The product of the clamped one-particle solutions has finite entropy
and satisfies (6) and (8), with the latter an equality. -/
theorem tensor_solution (ht : 0 < t) (hc : 0 < c) (hσ : 0 < σ)
    (e : OrthonormalBasis (Fin d) ℝ E) (hF : BoundedDivergence F f e)
    (hr : SmoothReference r t c) (heq : PointwiseReferenceEquation 0 F f r e σ t) (N : ℕ) :
    EntropySolution (MovingDensity.law (tensor N r) t) e F f 0 σ t :=
  (moving_tensor hr hc N).solution ht hσ e hF (tensor_equation hr heq N)

theorem MovingDensity.trace {p : ℝ → (Fin N → Cell d) → ℝ} (h : MovingDensity p t) :
    JointTraceContinuous (MovingDensity.law p t) t := by
  intro φ hφ
  have hc := h.continuous.mul (hφ.1.continuous.comp continuous_snd)
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := t)).prod
    (isCompact_Icc (a := (0 : Fin N → Cell d)) (b := 1))).exists_bound_of_continuousOn hc.continuousOn
  exact continuousOn_of_dominated (bound := fun _ => C)
    (fun s _ => (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun s hs => uniform_support.mono fun x hx => hC (s, x) ⟨hs, hx⟩)
    (integrable_const C)
    (ae_of_all _ fun x => (hc.comp (continuous_id.prodMk continuous_const)).continuousOn)

/-- Compare two smooth solutions with a common drift. No initial error
or particle correction is charged when their initial data agree. -/
theorem tensor_bound {a : ℝ → Cell d → ℝ} {b τ : ℝ}
    (ht : 0 < t) (hc : 0 < c) (hb : 0 < b) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E) (hF : BoundedDivergence F f e)
    (hr : SmoothReference r t c) (heq : PointwiseReferenceEquation 0 F f r e σ t)
    (ha : SmoothReference a t b) (haeq : PointwiseReferenceEquation 0 F f a e τ t)
    (hN : 0 < N) (s : ℝ) (hs : s ∈ Icc 0 t) :
    particleKL (torusVolume d) (tensor N a s) (r s) ≤
      particleKL (torusVolume d) (tensor N a 0) (r 0) +
        ENNReal.ofReal (viscosityRate σ τ (d * (FirstOrder.size r t / c)) * s) := by
  have hk := NegSobolev.zero (d := d) (ι := Fin d)
  have hd := DivergenceFreeKernel.zero.div_mem (d := d)
  obtain ⟨v, hv⟩ := theorem1_quadratic_uniform ht hc e hk hd hF (hr.regularity ht.le)
    (referenceExponent_mem d) (hr.compactFlux ht hk hd e.orthonormal hF heq)
  have hu := hv.of_continuous hN ht hτ (tensor_solution ht hb hτ e hF ha haeq N)
    hr.smooth.continuous.continuousOn (moving_tensor ha hb N).trace
  have h := hu.no_interaction hN hτ kernelNorm_zero s hs
  rwa [MovingDensity.law_eq _ hs, MovingDensity.law_eq _ (left_mem_Icc.mpr ht.le)] at h

end JabinWang.Checks
