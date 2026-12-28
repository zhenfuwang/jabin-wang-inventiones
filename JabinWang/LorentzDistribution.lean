import JabinWang.WeakDistribution

/-!
# Distribution functions for Proposition 2

A weak Lᵈ bound with scale B controls the integral over a set of mass
s by q B s^(1/q), where q is conjugate to d. Split the layer-cake
integral at B s^(-1/d). The proof applies on any finite measure space.
-/

namespace JabinWang
open MeasureTheory Set Real Filter
open scoped ENNReal

/-- Tail estimate in the normalization of Proposition 2.
The scale is a positive upper bound for the weak Lᵈ quasi-norm. -/
structure LorentzBound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (d : ℕ) (f : X → ℝ) (B : ℝ) : Prop where
  pos : 0 < B
  measurable : Measurable f
  tail : ∀ t : ℝ, 0 < t → μ.real {x | t ≤ |f x|} ≤ (B / t) ^ d

namespace LorentzBound
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {d : ℕ} {f : X → ℝ} {B q : ℝ}

omit [IsFiniteMeasure μ] in
theorem abs (h : LorentzBound μ d f B) : LorentzBound μ d (fun x => |f x|) B :=
  ⟨h.pos, (continuous_abs.measurable.comp h.measurable), fun t ht => by simpa only [abs_abs] using h.tail t ht⟩

omit [IsFiniteMeasure μ] in
theorem weakTail (h : LorentzBound μ d f B) : WeakTail μ (d : ℝ) f B :=
  ⟨h.pos,h.measurable,fun t ht => by simpa only [Real.rpow_natCast] using h.tail t ht⟩

theorem distribution (h : LorentzBound μ d f B) (hq : Real.HolderConjugate (d : ℝ) q)
    (S : Set X) : (∫⁻ x in S, ENNReal.ofReal |f x| ∂μ) ≤
      ENNReal.ofReal (q * B * μ.real S ^ q⁻¹) :=
  h.weakTail.distribution hq S

theorem integrable (h : LorentzBound μ d f B) (hd : 1 < d) : Integrable f μ :=
  h.weakTail.integrable (by exact_mod_cast hd)

theorem setIntegral_le (h : LorentzBound μ d f B) (hq : Real.HolderConjugate (d : ℝ) q)
    (S : Set X) : (∫ x in S, |f x| ∂μ) ≤ q * B * μ.real S ^ q⁻¹ :=
  h.weakTail.setIntegral_le hq S

end LorentzBound
end JabinWang
