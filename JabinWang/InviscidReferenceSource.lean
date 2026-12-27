import JabinWang.InviscidTransport
import JabinWang.TorusSlope

/-!
# Identifying the logarithmic heat source with the mean row

The average is first expanded under the reference law. The resulting
convolutions are the ones in the weak transport product rule. This
identification uses no spatial derivatives of the kernel.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set Finset FirstOrder
open scoped RealInnerProductSpace

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {p : ℝ × Cell d → ℝ} {g : ℝ → Fin d → Cell d → ℝ} {K : Fin d → Cell d → ℝ}
  {D : Cell d → ℝ} {B c C : ℝ}

theorem RegularDensity.score_slice (hr : RegularDensity p g c B C) (hc : 0 < c)
    {q : ℝ} (hm : (∫ x, p (q,x) ∂torusVolume d) = 1) :
    ScoreSlice (fun x => p (q,x)) (quotientGradient p g q) := by
  have hs := hr.slices q
  have he (j x) : p (q,x) * quotientGradient p g q j x = g q j x := by
    rw [quotientGradient, mul_div_cancel₀ _ (hc.trans_le (hs.lower x)).ne']
  refine ⟨hs.continuous.measurable, fun x => hc.le.trans (hs.lower x), hm,
    fun j => (hs.measurable j).div hs.continuous.measurable, ?_,
    ⟨B, fun x => hr.bounded (q,x)⟩, ⟨C, fun j x => ?_⟩⟩
  · simpa only [he] using hs.toTorusW11
  · rw [he]
    exact hs.bound j x

theorem row_mean_convolution {r : ℝ → Cell d → ℝ} (hk : IntegrableKernel K D)
    {q : ℝ} (hr : ScoreSlice (r q) (g q)) (x : Cell d) :
    rowMean K D r g (q,x) =
      (∑ j, cellConvolution (K j) (r q) x * g q j x) + cellConvolution D (r q) x := by
  obtain ⟨M, hb⟩ := hr.bounded
  have hi {k : Cell d → ℝ} (h : Integrable (fun y => k (x - y)) (torusVolume d)) :
      Integrable (fun y => k (x - y) * r q y) (torusVolume d) :=
    h.mul_of_top_left (memLp_top_of_bound hr.measurable.aestronglyMeasurable M (ae_of_all _ hb))
  have hj (j) (_ : j ∈ Finset.univ) := (hi ((hk.density j).left x)).mul_const (g q j x)
  have he (y) : r q y * pairField K D (g q) x y =
      (∑ j, K j (x-y) * r q y * g q j x) + D (x-y) * r q y := by
    rw [pairField, mul_add, Finset.mul_sum, mul_comm _ (D _)]
    congr 1
    apply sum_congr rfl
    intro j _
    ring
  rw [rowMean, hr.change]
  simp only [he, integral_add (integrable_finset_sum _ hj) (hi (hk.divergence.left x)),
    integral_finset_sum _ hj, integral_mul_const, cellConvolution]

theorem heat_source_eq (e : Fin d → E) (F : Cell d → E) (f : Cell d → ℝ)
    (σ : ℝ) (hk : IntegrableKernel K D) (hr : RegularDensity p g c B C) (hc : 0 < c)
    (hm : ∀ q, (∫ x, p (q,x) ∂torusVolume d) = 1) :
    logHeat e σ p (transportSource e F f K D p g) g =
      logSource e F f K D σ (Function.curry p) (quotientGradient p g) := by
  funext z
  obtain ⟨q,x⟩ := z
  have hp := (hc.trans_le (hr.lower (q,x))).ne'
  rw [logHeat, logSource, row_mean_convolution hk (hr.score_slice hc (hm q))]
  rw [transportSource, neg_div, add_div, mul_div_cancel_left₀ _ hp]
  have hcur : Function.curry p q = fun y => p (q,y) := rfl
  have hd (j) : flowVelocity e F K p q j x * g q j x / p (q,x) =
      quotientGradient p g q j x * ⟪F x, e j⟫ +
      cellConvolution (K j) (Function.curry p q) x * quotientGradient p g q j x := by
    simp only [flowVelocity, quotientGradient, hcur]
    ring
  simp only [sum_div, hd, Finset.sum_add_distrib, gradientVector, inner_sum,
    real_inner_smul_right, flowDivergence, hcur]
  ring

theorem RegularDensity.path (hr : RegularDensity p g c B C) (hc : 0 < c)
    (hm : ∀ q, (∫ x, p (q,x) ∂torusVolume d) = 1) (t : ℝ) :
    LogPath (Function.curry p) t (max (-Real.log c) (Real.log B)) :=
  ⟨hr.continuous.measurable, fun q _ x => hc.trans_le (hr.lower (q,x)), fun q _ => hm q,
    fun q _ x => log_range hc (hr.lower (q,x))
      ((le_abs_self _).trans (hr.bounded (q,x)))⟩

end JabinWang.Inviscid
