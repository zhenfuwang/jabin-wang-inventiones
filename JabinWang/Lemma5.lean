import JabinWang.MorreyDistribution
import JabinWang.MorreyExtended
import JabinWang.InviscidLawGrowth

/-!
# Lemma 5 at exponent d+1 and the weighted estimate in Section 2.7

A continuous representative is constructed from weak partial derivatives.
The pointwise estimate uses a centered maximal function restricted to
the geometric radii of the proof. For the moment estimate, a direct
covering argument bounds level sets of the slope itself. The reference
density enters through the two explicit comparisons with volume.
-/

namespace JabinWang
open MeasureTheory FirstOrder Inviscid Morrey
open scoped ENNReal

variable {d : ℕ} {G r : Cell d → ℝ} {f : Fin d → Cell d → ℝ} {c B M : ℝ}

noncomputable def Morrey.maximal (G : Cell d → ℝ) (x : Cell d) : ℝ≥0∞ :=
  ⨆ k : ℕ, ENNReal.ofReal
    ((localCost G x k / radius d k ^ d) ^ (((d+1 : ℕ) : ℝ)⁻¹))

theorem lemma5_cell {v : Cell d → ℝ} (h : WeakField v G)
    (hp : ∀ b : Fin d → ℤ, Function.Periodic v (fun j => (b j : ℝ)))
    {x : Cell d} (hx : maximal G x ≠ ∞) (y : Cell d) :
    |representative v x - representative v y| ≤
      slopeFactor d * (maximal G x).toReal * ‖torusPoint (x-y)‖ := by
  refine h.slope hp ENNReal.toReal_nonneg (fun k => ?_) y
  have ha : 0 < radius d k ^ d := pow_pos (radius_pos d k) _
  have hn : 0 ≤ localCost G x k / radius d k ^ d :=
    div_nonneg (integral_nonneg fun _ => by positivity) ha.le
  have he : (localCost G x k / radius d k ^ d) ^ (((d+1 : ℕ) : ℝ)⁻¹) ≤
      (maximal G x).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hx).mp (le_iSup
      (fun m => ENNReal.ofReal ((localCost G x m / radius d m ^ d) ^ (((d+1 : ℕ) : ℝ)⁻¹))) k)
  apply (div_le_iff₀ ha).mp
  have hl := pow_le_pow_left₀ (Real.rpow_nonneg hn _) he (d+1)
  rwa [Real.rpow_inv_natCast_pow hn (Nat.succ_ne_zero _)] at hl

theorem Morrey.VectorField.measurable (h : VectorField f G) : Measurable (slopes f) := by
  have ht : Measurable (fun z : Unit × Cell d => slopes f z.2) :=
    upperSlope_measurable (g := fun _ j => representative (f j))
      (fun j => (h.field j).continuous.measurable.comp measurable_snd)
  exact Measurable.of_uncurry_left (f := fun _ : Unit => slopes f) ht (x := ())

theorem Morrey.VectorField.moments (h : VectorField f G) (hg : PeriodicGrowth G M) :
    (∀ᵐ x ∂torusVolume d, slopes f x ≠ ∞) ∧
      LpGrowth (torusVolume d) (fun x => (slopes f x).toReal) (2 * weakConstant d M) :=
  extended_growth h.measurable (weakConstant_pos d hg.nonneg) (by
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (h.distribution hg)

noncomputable def slopeConstant (d : ℕ) (c B M : ℝ) :=
  max 1 B * (2 * weakConstant d (max 1 (1/c) * M))

theorem slopeConstant_nonneg (d : ℕ) (c B : ℝ) (hM : 0 ≤ M) :
    0 ≤ slopeConstant d c B M :=
  mul_nonneg (zero_le_one.trans (le_max_left _ _))
    (mul_nonneg zero_le_two (weakConstant_pos _ (mul_nonneg
      (zero_le_one.trans (le_max_left _ _)) hM)).le)

theorem lemma5_growth (h : VectorField f G)
    (hp : ∀ b : Fin d → ℤ, Function.Periodic G (fun j => (b j : ℝ)))
    (hM : 0 ≤ M) (hg : LpGrowth (law r) G M)
    (hc : 0 < c) (hl : ∀ x, c ≤ r x) (hb : ∀ x, r x ≤ B) :
    SlopeGrowth (law r) (fun j => representative (f j)) (slopeConstant d c B M) := by
  have hv := volume_le_law hc hl
  have hu := law_le_volume hb
  have he : PeriodicGrowth G (max 1 (1/c) * M) :=
    ⟨hp, mul_nonneg (zero_le_one.trans (le_max_left _ _)) hM,
      hg.of_measure_bound (le_max_left _ _) hv⟩
  obtain ⟨hfin,hn⟩ := h.moments he
  refine ⟨fun x => (slopes f x).toReal, fun _ => ENNReal.toReal_nonneg, ?_,
    hn.of_measure_bound (le_max_left _ _) hu⟩
  filter_upwards [(Measure.absolutelyContinuous_of_le_smul hu).ae_le hfin] with x hx
  exact upperSlope_bound (s := fun j => representative (f j))
    (fun j b => representative_periodic (h.periodic j b)) (fun j => (h.field j).continuous) hx

end JabinWang
