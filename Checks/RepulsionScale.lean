import Checks.RepulsionMarginal
import JabinWang.WeightedChaos

/-!
# A joint condition on the number of particles and observation time
-/

namespace JabinWang
namespace Checks.Repulsion

open MeasureTheory Set Finset Real RepulsivePotential
open scoped ENNReal RealInnerProductSpace ContDiff

variable {N d : ℕ} {σ T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E}

variable {p : (Fin N → Cell d) → ℝ} {k : ℕ} {j : Fin d} {e : Fin d → E}

open Filter
open scoped Topology

variable {m : ℕ → ℕ} {t u : ℕ → ℝ}
  {P : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ}
  {W : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell d) → E}

/-- At times tending to zero even the full joint error vanishes.
At times bounded away from zero sublinear order is necessary. -/
theorem scale_iff {Y : ℕ → ℝ≥0∞} {c C : ℝ} (hc : 0 < c)
    (ht : ∀ᶠ N in atTop, 0 ≤ t N)
    (hm : ∀ᶠ N in atTop, 0 < m N)
    (hb : ∀ᶠ N in atTop,
      ENNReal.ofReal (c * (min (t N) 1)^2 * (((m N:ℝ)-1) / N)^2) ≤ Y N ∧
        Y N ≤ (2 * m N * ENNReal.ofReal (C * (min (t N) 1)^2 / N)) ^ (1/2 : ℝ)) :
    Tendsto Y atTop (𝓝 0) ↔
      Tendsto (fun N => (m N:ℝ) / N * (min (t N) 1)^2) atTop (𝓝 0) := by
  constructor
  · intro h
    let f := fun N => c * (min (t N) 1)^2 * (((m N:ℝ)-1) / N)^2
    have hh : Tendsto (fun N => ENNReal.ofReal (f N)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
        (Eventually.of_forall fun _ => zero_le _) (hb.mono fun _ he => he.1)
    have hf : Tendsto f atTop (𝓝 0) := by
      have hp (N) : 0 ≤ f N := by unfold f; positivity
      simpa only [Function.comp_def, ENNReal.toReal_ofReal (hp _), ENNReal.toReal_zero]
        using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hh
    have hu := (hf.div_const c).sqrt.add tendsto_one_div_atTop_nhds_zero_nat
    rw [zero_div, sqrt_zero, add_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun _ => by positivity) ?_
    filter_upwards [ht,hm,eventually_gt_atTop 0] with N hn hk hN
    let z := min (t N) 1
    have hz : 0 ≤ z := le_min hn zero_le_one
    have hv : z ≤ 1 := min_le_right _ _
    have ha : 0 ≤ (m N:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hk)
    have he : f N / c = (z * (((m N:ℝ)-1)/N))^2 := by
      unfold f z
      rw [mul_pow, mul_assoc c, mul_div_cancel_left₀ _ hc.ne']
    rw [he, sqrt_sq (by positivity)]
    change (m N:ℝ) / N * z^2 ≤ _
    field_simp
    linarith only [mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hz hv)
      (Nat.cast_nonneg (α := ℝ) (m N)), hv]
  · intro h
    refine tendsto_of_weighted_KL (m := m)
      (H := fun N => ENNReal.ofReal (C * (min (t N) 1)^2 / N)) ?_ (hb.mono fun _ he => he.2)
    have hu := ENNReal.tendsto_ofReal (h.const_mul C)
    rw [mul_zero, ENNReal.ofReal_zero] at hu
    refine hu.congr' (Eventually.of_forall fun N => ?_)
    dsimp only
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    ring

end Checks.Repulsion

end JabinWang
