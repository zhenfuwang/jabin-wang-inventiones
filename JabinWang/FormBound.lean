import JabinWang.EnergyPairing
import JabinWang.WeakMoments

/-!
# Quadratic form bounds for external velocities
-/

namespace JabinWang

open MeasureTheory Real Set Filter Finset EnergyTest
open scoped ENNReal Topology ContDiff

variable {d : ℕ} {φ k g : Cell d → ℝ} {p q r a b A B C : ℝ}

/-- The constant multiplies the squared H¹ norm. The potential
enters through its absolute value. -/
structure FormBound (k : Cell d → ℝ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  integrable : Integrable k (torusVolume d)
  test : ∀ φ, PeriodicTest φ →
    (∫ x, |k x| * φ x ^ 2 ∂torusVolume d) ≤ C * cost φ

def FormMultiplier (k : Cell d → ℝ) : Prop := ∃ C, FormBound k C

theorem WeakTail.formBound (h : WeakTail (torusVolume d) r k B)
    (hp : Real.HolderConjugate r p) (hd : 1 < d) (hr : (d:ℝ)/2 ≤ r)
    (hb : ∀ t, |deriv Level.step t| ≤ C) :
    FormBound k (EnergyTest.constant d p B C) := by
  have hn := fee_nonneg d p
  have h₁ := hp.symm.pos
  have h₂ := h.pos
  exact ⟨by unfold EnergyTest.constant; positivity,h.integrable hp.lt,
    fun _ hφ => pairing h hp hd hr hφ hb⟩

theorem WeakTail.formMultiplier_of_ge (h : WeakTail (torusVolume d) r k B)
    (hd : 1 < d) (hr : 1 < r) (hle : (d:ℝ)/2 ≤ r) : FormMultiplier k := by
  obtain ⟨C,_,hb⟩ := Level.step_bounded
  exact ⟨_,h.formBound (Real.HolderConjugate.conjExponent hr) hd hle hb⟩

theorem WeakTail.formMultiplier (h : WeakTail (torusVolume d) ((d:ℝ)/2) k B)
    (hd : 2 < d) : FormMultiplier k := by
  have hd' : (2:ℝ) < d := by exact_mod_cast hd
  exact h.formMultiplier_of_ge (by omega) (by linarith) le_rfl

theorem FormMultiplier.of_memLp (hd : 2 < d) (hm : Measurable k)
    (hi : MemLp k (ENNReal.ofReal ((d:ℝ)/2)) (torusVolume d)) : FormMultiplier k := by
  have hd' : (2:ℝ) < d := by exact_mod_cast hd
  obtain ⟨B,hB⟩ := WeakTail.of_memLp (by linarith) hm hi
  exact hB.formMultiplier hd

namespace FormBound

theorem bound (h : FormBound k A) (he : A ≤ B) : FormBound k B :=
  ⟨h.nonneg.trans he,h.integrable,fun φ hφ =>
    (h.test φ hφ).trans (mul_le_mul_of_nonneg_right he (cost_nonneg _))⟩

theorem mono (h : FormBound k C) (hm : AEStronglyMeasurable g (torusVolume d))
    (he : ∀ᵐ x ∂torusVolume d, |g x| ≤ |k x|) : FormBound g C := by
  have hi := h.integrable.mono hm he
  refine ⟨h.nonneg,hi,fun φ hφ => le_trans ?_ (h.test φ hφ)⟩
  exact integral_mono_ae ((square_test hφ).integrable_mul_right hi.abs)
    ((square_test hφ).integrable_mul_right h.integrable.abs)
    (he.mono fun x hx => mul_le_mul_of_nonneg_right hx (sq_nonneg _))

theorem add (h : FormBound k A) (h' : FormBound g B) :
    FormBound (fun x => k x + g x) (A + B) := by
  refine ⟨add_nonneg h.nonneg h'.nonneg,h.integrable.add h'.integrable,fun φ hφ => ?_⟩
  rw [add_mul]
  refine le_trans ?_ (add_le_add (h.test _ hφ) (h'.test _ hφ))
  have hi := (square_test hφ).integrable_mul_right h.integrable.abs
  have hj := (square_test hφ).integrable_mul_right h'.integrable.abs
  rw [← integral_add hi hj]
  exact integral_mono ((square_test hφ).integrable_mul_right
    (h.integrable.add h'.integrable).abs) (hi.add hj) fun x =>
      (mul_le_mul_of_nonneg_right (abs_add_le _ _) (sq_nonneg (φ x))).trans_eq (add_mul _ _ _)

theorem const_mul (h : FormBound k C) (t : ℝ) :
    FormBound (fun x => t * k x) (|t| * C) := by
  refine ⟨mul_nonneg (abs_nonneg _) h.nonneg,h.integrable.const_mul _,fun φ hφ => ?_⟩
  simp only [abs_mul,mul_assoc,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (h.test _ hφ) (abs_nonneg _)

end FormBound

end JabinWang
