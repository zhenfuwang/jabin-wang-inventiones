import JabinWang.MorreyLocal
import JabinWang.DensityOverlap
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Integral

/-!
# A real-exponent smoothing estimate for Lemma 5

Jensen's inequality is used for a probability measure given by a
nonnegative bump. Its support localizes the estimate to the same
balls as in the integer-exponent proof.
-/

namespace JabinWang.Morrey
open MeasureTheory Real Set Metric
open scoped ENNReal Convolution

variable {d k : ℕ} {q : ℝ} {f G : Cell d → ℝ} {x z : Cell d}

theorem weighted_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {w u : Ω → ℝ} (hq : 1 ≤ q) (hw : ∀ y, 0 ≤ w y) (hm : Measurable w)
    (h1 : ∫ y, w y ∂μ = 1) (hi : Integrable (fun y => w y * u y) μ)
    (hp : Integrable (fun y => w y * |u y| ^ q) μ) :
    |∫ y, w y * u y ∂μ| ^ q ≤ ∫ y, w y * |u y| ^ q ∂μ := by
  let ν := lawOfDensity μ w
  letI : IsProbabilityMeasure ν := lawOfDensity_probability (ae_of_all _ hw) h1
  have hq' := zero_le_one.trans hq
  have he (g : Ω → ℝ) : (∫ y, g y ∂ν) = ∫ y, w y * g y ∂μ := by
    unfold ν lawOfDensity
    rw [integral_withDensity_eq_integral_toReal_smul
      hm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [smul_eq_mul, fun y => ENNReal.toReal_ofReal (hw y)]
  have ht (g : Ω → ℝ) : Integrable g ν ↔ Integrable (fun y => w y * g y) μ := by
    unfold ν lawOfDensity
    rw [integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [smul_eq_mul, fun y => ENNReal.toReal_ofReal (hw y)]
  rw [← he u, ← he (fun y => |u y| ^ q), ← Real.norm_eq_abs]
  refine (Real.rpow_le_rpow (norm_nonneg _) (norm_integral_le_integral_norm _) hq').trans ?_
  have hc : Continuous (fun a : ℝ => a ^ q) := continuous_id.rpow_const (fun _ => Or.inr hq')
  exact (convexOn_rpow hq).map_integral_le (f := fun y => |u y|) hc.continuousOn isClosed_Ici
    (ae_of_all _ fun y => Set.mem_Ici.mpr (abs_nonneg (u y))) ((ht u).mpr hi).abs ((ht _).mpr hp)

structure WeakFieldAt (q : ℝ) (f G : Cell d → ℝ) : Prop where
  one : 1 ≤ q
  dimension : (d : ℝ) < q
  integrable : LocallyIntegrable f volume
  power : LocallyIntegrable (fun y => |G y| ^ q) volume
  partials : ∀ j, ∃ g, WeakPartial volume f g (Pi.single j 1) ∧
    LocallyIntegrable g volume ∧ ∀ᵐ y ∂volume, |g y| ≤ |G y|

noncomputable def costAt (q : ℝ) (G : Cell d → ℝ) (x : Cell d) (k : ℕ) :=
  ∫ y in closedBall x (4 * radius d k), |G y| ^ q

theorem average_cost_at (hz : z ∈ closedBall x (2 * radius d k))
    (hG : LocallyIntegrable (fun y => |G y| ^ q) volume) (n : ℕ) :
    regularize (fun y => |G y| ^ q) (k+n) z ≤
      (dyadicScale d (k+n) + 1 : ℝ) ^ d * costAt q G x k := by
  let H := fun y => (|G y| ^ q) ^ (((d+1 : ℕ) : ℝ)⁻¹)
  have he (y) : |H y| ^ (d+1) = |G y| ^ q := by
    have hp := Real.rpow_nonneg (abs_nonneg (G y)) q
    rw [abs_of_nonneg (show 0 ≤ H y from Real.rpow_nonneg hp _)]
    exact Real.rpow_inv_natCast_pow hp (Nat.succ_ne_zero d)
  have hi : LocallyIntegrable (fun y => |H y| ^ (d+1)) volume := by simpa only [he] using hG
  simpa only [localCost, costAt, he] using average_cost hz hi n

end JabinWang.Morrey
