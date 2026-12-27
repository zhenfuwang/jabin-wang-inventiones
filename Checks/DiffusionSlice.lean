import Checks.DiffusionDistance

/-!
# A lower bound at every positive marginal order
-/

namespace JabinWang
namespace Checks.DiffusionGradient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology RealInnerProductSpace

variable {T s σ τ M : ℝ} {N k : ℕ}
  {w : Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)}
  {u : Fin k → ℝ × (Fin k → Cell 2) → EuclideanSpace ℝ (Fin 2)}


theorem single (hT : 0 < T) (hσ : 0 < σ) (hτ : 0 < τ) (hσM : σ ≤ M) (hτM : τ ≤ M)
    (hs : s ∈ Icc (T/2) T) (i : Fin 1) :
    slope M T * min (√(↑(1:ℕ):ℝ) * |σ-τ|) 1 ≤
      ∫ x, |tensorPartial (heatProfile τ s) (cellPartial 1 (heatProfile τ s)) i x -
        tensorPartial (heatProfile σ s) (cellPartial 1 (heatProfile σ s)) i x|
        ∂Measure.pi fun _ => torusVolume 2 := by
  have hM := hσ.trans_le hσM
  have ha := tensor_test (k := 0) hσ hτ ((half_pos hT).le.trans hs.1) i
  simp only [productDensity, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
    integral_const, measureReal_univ_eq_one, one_smul] at ha
  rw [Nat.cast_one, sqrt_one, one_mul]
  have hg := gap_pos M hT
  have he : slope M T ≤ π * gap M T := by
    have h := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right pi_pos.le (amplitude_le hM hT.le)) hg.le
    unfold slope
    linarith only [h, mul_pos pi_pos hg]
  refine le_trans ?_ ha
  calc
    _ ≤ π * gap M T * |σ-τ| :=
      mul_le_mul he (min_le_left _ _) (by positivity) (mul_pos pi_pos hg).le
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (gap_le hT hM hσM hτM hs) pi_pos.le

theorem slice_lower (hT : 0 < T) (hσ : 0 < σ) (hτ : 0 < τ) (hσM : σ ≤ M) (hτM : τ ≤ M)
    (hs : s ∈ Icc (T/2) T) (i : Fin k) :
    slope M T * min (√k * |σ-τ|) 1 ≤
      ∫ x, |tensorPartial (heatProfile τ s) (cellPartial 1 (heatProfile τ s)) i x -
        tensorPartial (heatProfile σ s) (cellPartial 1 (heatProfile σ s)) i x|
        ∂Measure.pi fun _ => torusVolume 2 := by
  match k with
  | 0 => exact Fin.elim0 i
  | 1 => exact single hT hσ hτ hσM hτM hs i
  | k+2 => exact many hT hσ hτ hσM hτM hs (Nat.succ_pos k) i

theorem integral_late {f : ℝ → ℝ} {L : ℝ} (hT : 0 < T)
    (hi : IntegrableOn f (Ioc 0 T)) (hp : ∀ s, 0 ≤ f s)
    (hb : ∀ᵐ s ∂volume.restrict (Icc 0 T), s ∈ Icc (T/2) T → L ≤ f s) :
    T / 2 * L ≤ ∫ s in Ioc 0 T, f s := by
  have ht : Ioc (T/2) T ⊆ Ioc 0 T := Ioc_subset_Ioc_left (half_pos hT).le
  have he : (∫ _ in Ioc (T/2) T, L) = T / 2 * L := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
      show T - T/2 = T/2 by ring, ENNReal.toReal_ofReal (half_pos hT).le]
  rw [← he]
  refine le_trans ?_ (setIntegral_mono_set hi (ae_of_all _ hp) (ae_of_all _ fun _ h => ht h))
  refine integral_mono_ae (integrable_const _) (hi.mono_set ht) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae_restrict_of_subset (ht.trans Ioc_subset_Icc_self) hb] with x hx he'
  exact he' (Ioc_subset_Icc_self hx)

theorem large_gap (hT : 0 < T) (hσ : 0 ≤ σ) (hσM : σ + 1 ≤ M) (hMτ : M ≤ τ)
    (hs : s ∈ Icc (T/2) T) :
    gap M T ≤ |heatAmplitude τ s - heatAmplitude σ s| := by
  have hσ' : σ ≤ M := by linarith
  have hM : 0 < M := by linarith only [hσ,hσM]
  have ht := right_mem_Icc.mpr ((half_pos hT).le.trans hs.1)
  have hu := amplitude_mono hM hσ' ht
  have hv := amplitude_mono (hM.trans_le hMτ) hMτ ht
  have hx : 1 ≤ |σ-M| := by rw [abs_of_nonpos (sub_nonpos.mpr hσ')]; linarith
  have he := (le_mul_of_one_le_right (gap_pos M hT).le hx).trans
    (gap_le hT hM hσ' le_rfl hs)
  rw [abs_of_nonpos (sub_nonpos.mpr hu)] at he
  rw [abs_of_nonpos (sub_nonpos.mpr (hv.trans hu))]
  linarith only [he, hv]

/-- For arbitrarily large particle diffusivities the mass of the
weighted product detects a fixed gap. This needs only one label. -/
theorem slice_all (hT : 0 < T) (hσ : 0 < σ) (hτ : 0 < τ) (hσM : σ + 1 ≤ M)
    (hs : s ∈ Icc (T/2) T) (i : Fin k) :
    slope M T * min (√k * |σ-τ|) 1 ≤
      ∫ x, |tensorPartial (heatProfile τ s) (cellPartial 1 (heatProfile τ s)) i x -
        tensorPartial (heatProfile σ s) (cellPartial 1 (heatProfile σ s)) i x|
        ∂Measure.pi fun _ => torusVolume 2 := by
  rcases le_total τ M with h|h
  · exact slice_lower hT hσ hτ (by linarith) h hs i
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    have hs' := (half_pos hT).le.trans hs.1
    have hm := weighted_l1_lower (integral_productDensity k (mass hτ hs'))
      (integral_productDensity k (mass hσ hs'))
      (ae_of_all _ fun x => Finset.prod_nonneg fun j _ => (positive hσ hs' (x j)).le)
      (heatAmplitude_pos τ s).le (heatAmplitude σ s)
    have hg := gap_pos M hT
    have he : slope M T ≤ π * gap M T := by
      have hu := mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right pi_pos.le (amplitude_le (by linarith : 0 < M) hT.le)) hg.le
      unfold slope
      linarith only [hu, mul_pos pi_pos hg]
    exact (mul_le_of_le_one_right (slope_pos M hT).le (min_le_right _ _)).trans
      (he.trans ((mul_le_mul_of_nonneg_left ((large_gap hT hσ.le hσM h hs).trans hm.1)
        pi_pos.le).trans (tensor_test hσ hτ hs' i)))

end Checks.DiffusionGradient

end JabinWang
