import JabinWang.CoverKL
import JabinWang.OrderedLabels

/-!
# Mean entropy and root mean square error for observable marginals
-/

namespace JabinWang
open MeasureTheory Function Finset
open scoped ENNReal

variable {X ι : Type*} [Fintype ι] {N k m : ℕ}
  {A : ι → Fin k ↪ Fin N}
variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {p : (Fin N → X) → ℝ} {r : X → ℝ}

theorem LabelCover.card_pos (h : LabelCover A m) (hm : 0 < m) (hN : 0 < N) :
    0 < Fintype.card ι :=
  Nat.pos_of_mul_pos_right (show 0 < Fintype.card ι * k from h.count.symm ▸ Nat.mul_pos hN hm)

/-- Take the L¹ norm separately for each selection, then take the root
mean square over the collection of selections. -/
noncomputable def coverError (μ : Measure X) (A : ι → Fin k ↪ Fin N)
    (p : (Fin N → X) → ℝ) (r : X → ℝ) : ℝ≥0∞ :=
  ((∑ a, eLpNorm (marginalDensity μ (A a) p - productDensity k r) 1
    (Measure.pi fun _ => μ) ^ 2) / Fintype.card ι) ^ (1 / 2 : ℝ)

theorem LabelCover.average_KL (hA : LabelCover A m) (hm : 0 < m) (hN : 0 < N) (hk : 0 < k)
    (hp : ∀ᵐ x ∂Measure.pi (fun _ => μ), 0 ≤ p x)
    (hn : (∫ x, p x ∂Measure.pi fun _ => μ) = 1)
    (hMp : Measurable p) (hr : ∀ y, 0 < r y) (hMr : Measurable r) (hR : ∫ y, r y ∂μ = 1) :
    (∑ a, particleKL μ (marginalDensity μ (A a) p) r) / Fintype.card ι ≤ particleKL μ p r :=
  (ENNReal.div_le_iff' (Nat.cast_pos.mpr (hA.card_pos hm hN)).ne' (ENNReal.natCast_ne_top _)).mpr
    (hA.sum_KL hm hN hk hp hn hMp hr hMr hR)

theorem LabelCover.error_le (hA : LabelCover A m) (hm : 0 < m) (hN : 0 < N) (hk : 0 < k)
    (hp : ∀ᵐ x ∂Measure.pi (fun _ => μ), 0 ≤ p x)
    (hn : (∫ x, p x ∂Measure.pi fun _ => μ) = 1)
    (hMp : Measurable p) (hr : ∀ y, 0 < r y) (hMr : Measurable r) (hR : ∫ y, r y ∂μ = 1) :
    coverError μ A p r ≤ (2 * k * particleKL μ p r) ^ (1 / 2 : ℝ) :=
  ENNReal.rpow_le_rpow
    ((ENNReal.div_le_iff' (Nat.cast_pos.mpr (hA.card_pos hm hN)).ne' (ENNReal.natCast_ne_top _)).mpr
      (hA.sum_error_sq hm hN hk hp hn hMp hr hMr hR)) (by norm_num)

/-- A uniformly random ordered sample without replacement. -/
noncomputable def rmsMarginalError (μ : Measure X) (k : ℕ)
    (p : (Fin N → X) → ℝ) (r : X → ℝ) : ℝ≥0∞ :=
  coverError μ (fun a : Fin k ↪ Fin N => a) p r

theorem rmsMarginalError_le (hk : 0 < k) (hle : k ≤ N)
    (hp : ∀ᵐ x ∂Measure.pi (fun _ => μ), 0 ≤ p x)
    (hn : (∫ x, p x ∂Measure.pi fun _ => μ) = 1)
    (hMp : Measurable p) (hr : ∀ y, 0 < r y) (hMr : Measurable r) (hR : ∫ y, r y ∂μ = 1) :
    rmsMarginalError μ k p r ≤ (2 * k * particleKL μ p r) ^ (1 / 2 : ℝ) := by
  obtain ⟨_,hm,hA⟩ := ordered_cover hk hle
  exact hA.error_le hm (hk.trans_le hle) hk hp hn hMp hr hMr hR

end JabinWang
