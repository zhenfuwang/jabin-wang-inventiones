import JabinWang.PeriodicWaves
import JabinWang.PeriodicProductRule

/-!
# Transverse tests and the initial horizontal mode
-/

namespace JabinWang

open MeasureTheory Filter Set Waves
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace ShearRegularity

variable {d : ℕ} {i : Fin d} {a b c B C M L T σ t p q : ℝ}
  {f g v z : Cell d → ℝ} {r : ℝ → Cell d → ℝ}

/-- Invariance in the direction of the shear, including nonintegral shifts. -/
def Transverse (i : Fin d) (f : Cell d → ℝ) : Prop :=
  ∀ s : ℝ, Function.Periodic f (s • (Pi.single i 1 : Cell d))

/-- A horizontal perturbation of the constant density. -/
noncomputable def datum (i : Fin d) (a : ℝ) (x : Cell d) : ℝ := 1 + a * cosine i x

theorem datum_test (i : Fin d) (a : ℝ) : PeriodicTest (datum i a) := by
  exact ⟨contDiff_const.add (contDiff_const.mul (cosine_test i).1),
    fun b x => by rw [datum, datum, (cosine_test i).2 b x]⟩

theorem datum_lower (i : Fin d) (a : ℝ) (x : Cell d) : 1 - |a| ≤ datum i a x := by
  have h := (abs_mul a (cosine i x)).trans_le
    ((mul_le_mul_of_nonneg_left (cosine_bound i x) (abs_nonneg a)).trans_eq (mul_one _))
  unfold datum
  linarith [(abs_le.mp h).1]

theorem datum_mass (i : Fin d) (a : ℝ) :
    (∫ x, datum i a x ∂torusVolume d) = 1 := by
  unfold datum
  rw [integral_add (integrable_const _) ((cosine_test i).integrable.const_mul a),
    integral_const_mul, cosine_mean]
  simp

theorem Transverse.partial (ht : Transverse i z) (hz : PeriodicTest z) (x : Cell d) :
    cellPartial i z x = 0 := by
  let e : Cell d := Pi.single i 1
  have h : HasDerivAt (fun s : ℝ => x + s • e) e 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add x
  have H : HasDerivAt (fun s : ℝ => z (x + s • e)) (cellPartial i z x) 0 := by
    have hs := (hz.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
    simpa only [zero_smul, add_zero, Function.comp_def] using hs
  rw [show (fun s : ℝ => z (x + s • e)) = fun _ : ℝ => z x from funext fun s => ht s x] at H
  exact H.unique (hasDerivAt_const _ _)

theorem Transverse.sine_product (ht : Transverse i z) (hz : PeriodicTest z) (x : Cell d) :
    cellPartial i (fun y => sine i y * z y) x = k * cosine i x * z x := by
  simp only [(sine_test i).product_partial hz i, sine_partial, ite_true, ht.partial hz, mul_zero,
    add_zero]

theorem Transverse.cosine_mean (ht : Transverse i g)
    (hg : ∀ b : Fin d → ℤ, Function.Periodic g (fun j => (b j : ℝ))) :
    (∫ x, g x * cosine i x ∂torusVolume d) = 0 := by
  have hs := integral_cell_shift (f := fun x => g x * cosine i x)
    (fun b x => by simp only [hg b x, (cosine_test i).2 b x])
    ((1/2 : ℝ) • (Pi.single i 1 : Cell d))
  have hc (x : Cell d) :
      cosine i (x + (1/2 : ℝ) • (Pi.single i 1 : Cell d)) = - cosine i x := by
    simp only [cosine, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
      add_mul, k, show (1/2 : ℝ) * (2 * Real.pi) = Real.pi by ring, Real.cos_add_pi]
  simp only [ht _ _, hc, mul_neg, integral_neg] at hs
  linarith

theorem Transverse.cosine_square (ht : Transverse i g)
    (hg : ∀ b : Fin d → ℤ, Function.Periodic g (fun j => (b j : ℝ)))
    (hi : Integrable g (torusVolume d)) :
    (∫ x, g x * cosine i x ^ 2 ∂torusVolume d) = (∫ x, g x ∂torusVolume d) / 2 := by
  have hs := integral_cell_shift (f := fun x => g x * cosine i x ^ 2)
    (fun b x => by simp only [hg b x, (cosine_test i).2 b x])
    ((1/4 : ℝ) • (Pi.single i 1 : Cell d))
  have hc (x : Cell d) :
      cosine i (x + (1/4 : ℝ) • (Pi.single i 1 : Cell d)) = - sine i x := by
    simp only [cosine, sine, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
      add_mul, k, show (1/4 : ℝ) * (2 * Real.pi) = Real.pi / 2 by ring, Real.cos_add_pi_div_two]
  simp only [ht _ _, hc, neg_sq] at hs
  have H : (∫ x, g x * sine i x ^ 2 ∂torusVolume d) +
      (∫ x, g x * cosine i x ^ 2 ∂torusVolume d) = ∫ x, g x ∂torusVolume d := by
    have hi' (u : Cell d → ℝ) (hu : PeriodicTest u) :
        Integrable (fun x => g x * u x ^ 2) (torusVolume d) := by
      simpa only [sq] using (hu.product hu).integrable_mul_right hi
    rw [← integral_add (hi' _ (sine_test i)) (hi' _ (cosine_test i))]
    simp only [← mul_add, Waves.unit, mul_one]
  linarith

end ShearRegularity

end JabinWang
