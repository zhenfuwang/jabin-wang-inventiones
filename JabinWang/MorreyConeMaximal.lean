import JabinWang.MorreyNearCritical

/-!
# An anchor with a small maximal function for the conical sum
-/

namespace JabinWang
open MeasureTheory Set Filter Finset Morrey Inviscid
open scoped ENNReal NNReal Topology

namespace Morrey

noncomputable section

variable {m n : ℕ} {q A B C : ℝ} {x : Cell 2}

theorem conePower_periodic (n : ℕ) (q : ℝ) (b : Fin 2 → ℤ) :
    Function.Periodic (conePower n q) (fun j => (b j : ℝ)) :=
  (coneSum_w11 n).gradient_power_periodic q b

/-- The anchor may also be constrained to any given full-measure set. -/
theorem cone_anchor (hn : 0 < n) (hl : 2 ≤ q) (hu : q ≤ nearExponent n)
    {P : Cell 2 → Prop} (hp : ∀ᵐ x ∂torusVolume 2, P x) :
    ∃ x, P x ∧ maxPower q (coneSlope n) x ≤
      ENNReal.ofReal (1000000 * (n : ℝ)) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have ha : 0 < 1000000 * (n : ℝ) := by positivity
  have h := centered_weak_one (conePower_periodic n q) (conePower_integrable hl hu) ha
  by_contra he
  have hs : {x | ENNReal.ofReal (1000000 * (n : ℝ)) < centeredMaximal (conePower n q) x}
      =ᵐ[torusVolume 2] Set.univ := by
    filter_upwards [hp] with x hx
    exact propext (iff_true_intro (show ENNReal.ofReal (1000000 * (n : ℝ)) <
      centeredMaximal (conePower n q) x from lt_of_not_ge fun hle => he ⟨x,hx,hle⟩))
  rw [Measure.real,measure_congr hs,measure_univ,ENNReal.toReal_one,le_div_iff₀ ha] at h
  linarith only [h,conePower_bound hl hu,hn']

theorem cone_anchor_root (hn : 0 < n) (hq : 2 ≤ q)
    (hx : maxPower q (coneSlope n) x ≤ ENNReal.ofReal (1000000 * (n : ℝ))) :
    (maxPower q (coneSlope n) x).toReal ^ q⁻¹ ≤
      Real.sqrt (1000000 * (n : ℝ)) := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : 1 ≤ 1000000 * (n : ℝ) := by linarith
  rw [Real.sqrt_eq_rpow]
  refine (Real.rpow_le_rpow ENNReal.toReal_nonneg
    (ENNReal.toReal_le_of_le_ofReal (zero_le_one.trans hp) hx)
    (inv_nonneg.mpr (by linarith : 0 ≤ q))).trans ?_
  exact Real.rpow_le_rpow_of_exponent_le hp (by
    rw [one_div]
    exact (inv_le_inv₀ (by linarith : 0 < q) zero_lt_two).mpr hq)

end
end Morrey
end JabinWang
