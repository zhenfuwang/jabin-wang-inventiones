import JabinWang.ShearDualMoment

/-!
# A positive lower bound from the initial Fourier mode
-/

namespace JabinWang

open MeasureTheory Filter Set Waves
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace ShearRegularity

variable {d : ℕ} {i : Fin d} {a b c B C M L T σ t p q : ℝ}
  {f g v z : Cell d → ℝ} {r : ℝ → Cell d → ℝ}

/-- An integrable signed shear profile on a cell of arbitrary dimension. -/
structure Profile (i : Fin d) (f : Cell d → ℝ) : Prop where
  measurable : Measurable f
  periodic : ∀ b : Fin d → ℤ, Function.Periodic f (fun j => (b j : ℝ))
  integrable : Integrable f (torusVolume d)
  transverse : Transverse i f

theorem Profile.product (hf : Profile i f) (hz : PeriodicTest z) (ht : Transverse i z) :
    Profile i (fun x => f x * z x) :=
  ⟨hf.measurable.mul hz.1.continuous.measurable,
    fun b x => by simp only [hf.periodic b x, hz.2 b x],
    hz.integrable_mul_right hf.integrable,
    fun s x => by simp only [hf.transverse s x, ht s x]⟩

theorem Profile.initial_mode (hf : Profile i f) (a : ℝ) :
    (∫ x, f x * (datum i a x * cosine i x) ∂torusVolume d) =
      a / 2 * ∫ x, f x ∂torusVolume d := by
  have he : (fun x => f x * (datum i a x * cosine i x)) =
      fun x => f x * cosine i x + a * (f x * cosine i x ^ 2) := by
    funext x; unfold datum; ring
  have hi : Integrable (fun x => f x * cosine i x ^ 2) (torusVolume d) := by
    simpa only [sq] using ((cosine_test i).product (cosine_test i)).integrable_mul_right hf.integrable
  rw [he, integral_add ((cosine_test i).integrable_mul_right hf.integrable) (hi.const_mul _),
    integral_const_mul, hf.transverse.cosine_mean hf.periodic,
    hf.transverse.cosine_square hf.periodic hf.integrable]
  ring

theorem Profile.close_mode (hf : Profile i f)
    (hv : Measurable v) (hB : ∀ x, |v x| ≤ B)
    (hc : ∀ᵐ x ∂torusVolume d, |v x - datum i a x| ≤ a/4) :
    a/2 * (∫ x, f x ∂torusVolume d) - a/4 * (∫ x, |f x| ∂torusVolume d) ≤
      ∫ x, f x * (v x * cosine i x) ∂torusVolume d := by
  rw [← hf.initial_mode, ← integral_const_mul,
    ← integral_sub (((datum_test i a).product (cosine_test i)).integrable_mul_right hf.integrable)
      (hf.integrable.abs.const_mul _)]
  have hi : Integrable (fun x => f x * v x) (torusVolume d) :=
    hf.integrable.mul_of_top_left (memLp_top_of_bound hv.aestronglyMeasurable B (ae_of_all _ hB))
  have hj := (cosine_test i).integrable_mul_right hi
  simp only [mul_assoc] at hj
  refine integral_mono_ae
    ((((datum_test i a).product (cosine_test i)).integrable_mul_right hf.integrable).sub
      (hf.integrable.abs.const_mul _)) hj ?_
  filter_upwards [hc] with x hx
  have h : |(v x - datum i a x) * cosine i x * f x| ≤ a/4 * |f x| := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (abs_nonneg _) (cosine_bound i x)).trans hx) (abs_nonneg _)
  linarith only [(abs_le.mp h).1]

/-- The signed test costs one copy of the absolute pairing. The
initial mode supplies twice that amount on tests aligned with the shear. -/
theorem Profile.transport_lower (hf : Profile i f)
    (hv : Measurable v) (hB : ∀ x, |v x| ≤ B)
    (hc : ∀ᵐ x ∂torusVolume d, |v x - datum i a x| ≤ a/4)
    (hz : PeriodicTest z) (ht : Transverse i z) :
    k * (a/4) * pairing f z ≤
      ∫ x, (v x * f x) * cellPartial i (fun y => sine i y * z y) x ∂torusVolume d := by
  have he : (fun x => (v x * f x) * cellPartial i (fun y => sine i y * z y) x) =
      fun x => k * (f x * z x * (v x * cosine i x)) := by
    funext x; rw [ht.sine_product hz]; ring
  rw [he, integral_const_mul, mul_assoc, pairing]
  apply mul_le_mul_of_nonneg_left _ k_pos.le
  linarith only [(hf.product hz ht).close_mode hv hB hc]

end ShearRegularity

end JabinWang
