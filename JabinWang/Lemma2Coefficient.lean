import JabinWang.Proposition1Nine
import JabinWang.ScoreDissipation

/-!
# The linear viscosity remainder in Lemma 2
-/

namespace JabinWang

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {u w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {I D H : ℝ → ℝ} {s T σ τ β M B C c : ℝ}


/-- C₁ at positive time. The bound M concerns the spatial log gradient. -/
noncomputable def lemma2Coefficient (N : ℕ) (S₀ : ℝ) (κ : KernelDistribution d)
    (f : Cell d → ℝ) (β M s : ℝ) : ℝ :=
  1 / (N * s) * (2 / β) * S₀ + 2 * M ^ 2 +
    frobeniusNegativeNorm (kernelDiv κ) ^ 2 / β ^ 2 + 2 * divergenceSize f / β

theorem lemma2Coefficient_mul {S₀ : ℝ} (hs : 0 < s) :
    lemma2Coefficient N S₀ κ f β M s * s =
      fisherBudget N S₀ κ f β s + 2 * s * M ^ 2 := by
  unfold lemma2Coefficient fisherBudget
  simp only [div_eq_mul_inv,mul_inv_rev]
  have he := inv_mul_cancel₀ hs.ne'
  linear_combination (↑N)⁻¹ * 2 * β⁻¹ * S₀ * he

variable {X : Type*} [MeasurableSpace X] {m : Measure X} [SigmaFinite m]
  {a b : Fin N → ℝ × X → E} {p : ℝ → X → ℝ}

/-- Keep the signed interaction and the slack in (8). R bounds the
particle score energy per particle. -/
theorem ScoreEvolution.linear_remainder (h : ScoreEvolution m p a b I H D σ τ T)
    (hβ : β ≤ τ) (hs : s ∈ Icc 0 T) {R : ℝ}
    (hu : scoreEnergy (particleLaw m p s) a / N ≤ R)
    (hv : scoreEnergy (particleLaw m p s) b / N ≤ s * M ^ 2) :
    H s + D s / N + β * relativeInformation m p a b s ≤
      H 0 + (∫ z in (0 : ℝ)..s, I z) + (R + 2 * s * M ^ 2) * |σ - τ| := by
  let μ := particleLaw m p s
  have hle := particleLaw_mono m p hs.2
  have ha (i) : MemLp (a i) 2 μ := (h.particle i).mono_measure hle
  have hb (i) : MemLp (b i) 2 μ := (h.reference i).mono_measure hle
  have hδ := (le_abs_self _).trans (viscosity_mismatch_le (σ := τ) (σN := σ) ha hb rfl)
  rw [abs_sub_comm τ σ] at hδ
  have hd := add_le_add hδ (mul_le_mul_of_nonneg_right (neg_le_neg hβ)
    (scoreEnergy_nonneg μ (a-b)))
  have hm := div_le_div_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) N)
  rw [h.identity s hs,relativeInformation]
  unfold scoreDiffusion
  simp only [add_div,sub_div,mul_div_assoc,neg_mul,neg_div] at hm
  have hr := mul_le_mul_of_nonneg_left (add_le_add hu
    (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2))) (abs_nonneg (σ-τ))
  dsimp only [μ] at hm
  simp only [sub_div,mul_div_assoc]
  linarith only [hm, hr]
end JabinWang
