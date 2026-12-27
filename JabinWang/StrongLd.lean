import JabinWang.Proposition2

/-!
# Strong Lᵈ data in Section 1.3

Markov's inequality gives the weak tail bound. An almost everywhere
measurable representative suffices for the strong-space conclusion.
-/

namespace JabinWang
open MeasureTheory Set Finset Real Filter
open scoped ENNReal

variable {d : ℕ} {B : ℝ} {K : Fin d → Cell d → ℝ}

theorem LorentzBound.of_moment {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hd : d ≠ 0) (hB : 0 < B)
    (hf : Measurable f) (hp : MemLp f (↑d) μ) (hb : (∫ x, ‖f x‖ ^ d ∂μ) ≤ B ^ d) :
    LorentzBound μ d f B := by
  refine ⟨hB, hf, fun t ht => ?_⟩
  have hm := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun x => pow_nonneg (norm_nonneg (f x)) d)
    (hp.integrable_norm_pow hd) (t ^ d)
  rw [div_pow, le_div_iff₀ (by positivity), mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by positivity)) (hm.trans hb)
  exact fun x hx => pow_le_pow_left₀ ht.le hx d

theorem LorentzBound.of_bounded {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} (d : ℕ) (hB : 0 < B)
    (hf : Measurable f) (hb : ∀ᵐ x ∂μ, |f x| ≤ B) :
    LorentzBound μ d f B := by
  refine ⟨hB, hf, fun t ht => ?_⟩
  rcases le_or_gt t B with he | he
  · exact ((measureReal_mono (subset_univ _)).trans_eq (measureReal_univ_eq_one (μ := μ))).trans
      (one_le_pow₀ ((one_le_div ht).mpr he))
  have hz : μ {x | t ≤ |f x|} = 0 := by
    have hn : ∀ᵐ x ∂μ, ¬ t ≤ |f x| := hb.mono fun _ hx => not_le.mpr (hx.trans_lt he)
    simpa only [not_not] using ae_iff.mp hn
  rw [Measure.real, hz, ENNReal.toReal_zero]
  positivity

theorem proposition2_strong (hd : 1 < d) (hk : ∀ i, MemLp (K i) (↑d) (torusVolume d))
    (hz : ∀ i, (∫ x, K i x ∂torusVolume d) = 0) : NegSobolev (functionKernel K) := by
  choose u hu _ he using fun i => cell_periodic_version (hk i).1.aemeasurable
  have hp (i) : MemLp (u i) (↑d) (torusVolume d) := (hk i).ae_eq (he i).symm
  let A := fun i => ∫ x, ‖u i x‖ ^ d ∂torusVolume d
  let B := max 1 (∑ i, A i)
  have hB : 1 ≤ B := le_max_left _ _
  have hpos (i) : 0 ≤ A i := integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _
  have hb (i) : A i ≤ B ^ d := by
    refine (single_le_sum (fun j _ => hpos j) (Finset.mem_univ i)).trans ?_
    exact (le_max_right _ _).trans (le_self_pow₀ hB (by omega))
  have h (i) := LorentzBound.of_moment (by omega : d ≠ 0) (zero_lt_one.trans_le hB)
    (hu i) (hp i) (hb i)
  have heq : functionKernel K = functionKernel u := by
    funext i φ
    exact integral_congr_ae ((he i).symm.mul (ae_eq_refl φ))
  rw [heq]
  exact proposition2 hd h fun i => (integral_congr_ae (he i)).trans (hz i)

end JabinWang
