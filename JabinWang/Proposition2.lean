import JabinWang.LorentzPairing
import JabinWang.FunctionEstimate
import JabinWang.AbsolutePotential

/-!
# Proposition 2

In dimension greater than one, weak Lᵈ functions have bounded
divergence potentials after subtraction of the spatial mean. The
zero-mean convention in Definition 1 gives the statement for the
original kernel. The same construction applies to absolute values.
-/

namespace JabinWang
open MeasureTheory Real
open scoped ENNReal

variable {d : ℕ} {ι : Type*} {k : ι → Cell d → ℝ} {f φ : Cell d → ℝ}
  {K : Fin d → Cell d → ℝ} {B : ℝ}

/-- Uniform cost from the endpoint estimate with a fixed smooth step. -/
noncomputable def lorentzCost (d : ℕ) (B : ℝ) :=
  Real.conjExponent d * B * (2 + Level.step_bounded.choose)

theorem lorentzCost_nonneg (hd : 1 < d) (hB : 0 ≤ B) : 0 ≤ lorentzCost d B := by
  have hq := (Real.HolderConjugate.conjExponent (show (1 : ℝ) < d by exact_mod_cast hd)).symm.pos
  have h := Level.step_bounded.choose_spec.1
  unfold lorentzCost
  positivity

theorem integral_center_right (hi : Integrable f (torusVolume d)) (hφ : PeriodicTest φ) :
    (∫ x, f x * cellCenter φ x ∂torusVolume d) =
      (∫ x, f x * φ x ∂torusVolume d) -
        (∫ x, f x ∂torusVolume d) * (∫ x, φ x ∂torusVolume d) := by
  simp only [cellCenter, mul_sub]
  rw [integral_sub (hφ.integrable_mul_right hi) (hi.mul_const _), integral_mul_const]

theorem integral_center_left (hi : Integrable f (torusVolume d)) (hφ : PeriodicTest φ) :
    (∫ x, cellCenter f x * φ x ∂torusVolume d) =
      (∫ x, f x * cellCenter φ x ∂torusVolume d) := by
  rw [integral_center_right hi hφ]
  simp only [cellCenter, sub_mul]
  rw [integral_sub (hφ.integrable_mul_right hi) (hφ.integrable.const_mul _), integral_const_mul]

theorem LorentzBound.centered_bound (h : LorentzBound (torusVolume d) d f B)
    (hd : 1 < d) (hφ : PeriodicTest φ) :
    |∫ x, f x * cellCenter φ x ∂torusVolume d| ≤ lorentzCost d B * testVariation φ :=
  h.centered_pairing (Real.HolderConjugate.conjExponent (by exact_mod_cast hd)) hφ
    Level.step_bounded.choose_spec.1 Level.step_bounded.choose_spec.2

theorem proposition2_centered (hd : 1 < d) (hB : 0 ≤ B)
    (h : ∀ i, LorentzBound (torusVolume d) d (k i) B) :
    PotentialSize (fun i φ => ∫ x, cellCenter (k i) x * φ x ∂torusVolume d) (lorentzCost d B) := by
  have hi (i) : Integrable (cellCenter (k i)) (torusVolume d) :=
    ((h i).integrable hd).sub (integrable_const _)
  apply (testLinear_of_integrable hi).potentialSize (lorentzCost_nonneg hd hB)
  intro i φ hφ
  rw [integral_center_left ((h i).integrable hd) hφ]
  exact (h i).centered_bound hd hφ

theorem proposition2_bound (hd : 1 < d) (hB : 0 ≤ B)
    (h : ∀ i, LorentzBound (torusVolume d) d (k i) B)
    (hz : ∀ i, (∫ x, k i x ∂torusVolume d) = 0) :
    PotentialSize (fun i φ => ∫ x, k i x * φ x ∂torusVolume d) (lorentzCost d B) := by
  simpa only [cellCenter, hz, sub_zero] using proposition2_centered hd hB h

/-- Proposition 2 with the zero-mean normalization of Definition 1. -/
theorem proposition2 (hd : 1 < d) (h : ∀ i, LorentzBound (torusVolume d) d (K i) B)
    (hz : ∀ i, (∫ x, K i x ∂torusVolume d) = 0) : NegSobolev (functionKernel K) :=
  ⟨_, proposition2_bound hd (h ⟨0, by omega⟩).pos.le h hz⟩

theorem LorentzBound.absolutePotential (h : LorentzBound (torusVolume d) d f B) (hd : 1 < d) :
    AbsolutePotential f := by
  obtain ⟨_, V, hV, hb⟩ := proposition2_centered (ι := Unit)
    (k := fun _ x => |f x|) hd h.pos.le (fun _ => h.abs)
  refine ⟨∫ x, |f x| ∂torusVolume d, V (), fun j =>
    MemLp.of_bound (hb () j).1.aestronglyMeasurable _ (hb () j).2.2, fun φ hφ => ?_⟩
  have he := hV () φ hφ
  dsimp only at he
  rw [integral_center_left (h.integrable hd).abs hφ,
    integral_center_right (h.integrable hd).abs hφ] at he
  linarith only [he]

end JabinWang
