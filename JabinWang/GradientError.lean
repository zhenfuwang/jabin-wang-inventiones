import JabinWang.TensorSlab
import JabinWang.ConfigurationL1
import JabinWang.FisherL1

/-!
# Unweighted L¹ error of one spatial derivative

Compare the derivative first to the density times the reference score,
then replace the density by its reference product. This separates the
Fisher contribution from the L¹ error of the densities.
-/

namespace JabinWang
open MeasureTheory Set Real
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {r v : ℝ → Cell d → ℝ} {t c M B : ℝ}

noncomputable def derivativeError (w : Fin N → ℝ × (Fin N → Cell d) → E)
    (e : Fin d → E) (r : ℝ → Cell d → ℝ) (t : ℝ) (i : Fin N) : ℝ :=
  ∫ z, ‖w i z - tensorGradient N e r i z‖ ∂configurationMeasure (torusVolume d) N t

theorem derivativeError_nonneg (w : Fin N → ℝ × (Fin N → Cell d) → E)
    (e : Fin d → E) (r : ℝ → Cell d → ℝ) (t : ℝ) (i : Fin N) : 0 ≤ derivativeError w e r t i :=
  integral_nonneg fun _ => norm_nonneg _

theorem derivativeError_split (w : Fin N → ℝ × (Fin N → Cell d) → E)
    (e : Fin d → E) (r : ℝ → Cell d → ℝ) (i : Fin N) (z : ℝ × (Fin N → Cell d)) (a : ℝ)
    {L : ℝ} (hb : ‖canonicalScore N e r i z‖ ≤ L) :
    ‖w i z - tensorGradient N e r i z‖ ≤ ‖w i z - a • canonicalScore N e r i z‖ +
      ‖a - tensorFlow N r z.1 z.2‖ * L := by
  have h := dist_triangle (w i z) (a • canonicalScore N e r i z) (tensorGradient N e r i z)
  simp only [dist_eq_norm, tensorGradient, ← sub_smul, norm_smul] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (norm_nonneg _)))

theorem GradientSlab.derivativeError_le_of_score (h : GradientSlab ρ w e t) (he : Orthonormal ℝ e)
    (hc : 0 < c) (ht : 0 ≤ t)
    (hs : ScoreSlab r t c M) (hv : ReferenceVersion r v t c) (hB : 0 ≤ B)
    (hu : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      eLpNorm (ρ s - productDensity N (r s)) 1 (Measure.pi fun _ => torusVolume d) ≤ ENNReal.ofReal B)
    (i : Fin N) :
    derivativeError w e r t i ≤ √t * √(coordinateInformation ρ w e r t i) +
      t * B * (d * (M / c)) := by
  let L := (d : ℝ) * (M / c)
  have hL : 0 ≤ L := mul_nonneg (Nat.cast_nonneg _)
    (div_nonneg hs.nonneg hc.le)
  have hq := hs.tensor he hc ht hv N
  have hi := ((h.data i).gradient.sub (hq.data i).gradient).norm
  have hj := (h.probability.integrable.sub hq.probability.integrable).norm
  obtain ⟨ha, hb⟩ := (h.data i).residual_le (b := canonicalScore N e r i)
    (h.cost_integrable_of_score he hc hs i)
  have hl := h.probability.l1_integral_le hq.probability ht hB hu
  have heq : (∫ z, Function.uncurry ρ z ∂configurationMeasure (torusVolume d) N t) = t :=
    h.probability.integral_eq_time ht
  rw [heq] at hb
  refine (integral_mono_ae hi (ha.add (hj.mul_const L)) ?_).trans ?_
  · filter_upwards [hs.bound he hc i] with z hz
    exact derivativeError_split w e r i z (ρ z.1 z.2) hz
  · simp only [Pi.add_apply]
    rw [integral_add ha (hj.mul_const L), integral_mul_const]
    exact add_le_add hb (mul_le_mul_of_nonneg_right hl hL)

theorem GradientSlab.derivativeError_le (h : GradientSlab ρ w e t) (he : Orthonormal ℝ e)
    (hc : 0 < c) (ht : 0 ≤ t)
    (hs : SobolevSlab r (kernelFields 0 0 (canonicalGrad r) (canonicalHess r)) t c M)
    (hM : 0 ≤ M) (hv : ReferenceVersion r v t c) (hB : 0 ≤ B)
    (hu : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      eLpNorm (ρ s - productDensity N (r s)) 1 (Measure.pi fun _ => torusVolume d) ≤ ENNReal.ofReal B)
    (i : Fin N) :
    derivativeError w e r t i ≤ √t * √(coordinateInformation ρ w e r t i) +
      t * B * (d * (FirstOrder.size r t / c)) :=
  GradientSlab.derivativeError_le_of_score h he hc ht (hs.score hM) hv hB hu i

end JabinWang
