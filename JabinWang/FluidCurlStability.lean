import JabinWang.FluidRelativeVorticity

/-!
# Uniform enstrophy estimates from Theorem 2 for smooth periodic fluid solutions
-/

namespace JabinWang
namespace Fluid

open MeasureTheory Set Filter SquareGreen
open scoped ContDiff Topology

noncomputable section

variable {f g : Scalar} {u : Velocity} {σ t : ℝ} {z : Point}


open Inviscid

variable {p q : Scalar} {v : Velocity} {T τ B : ℝ}

private theorem uniform_factor {x y m D A : ℝ} (ht : t ∈ Icc 0 T) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hm : 0 ≤ m) (hl : m ≤ D * y) :
    3 * Real.exp (A * t) * (x + m) ≤
      3 * Real.exp (|A| * T) * (1 + |D|) * (x + y) := by
  rw [mul_assoc (3 * Real.exp _)]
  have he : A * t ≤ |A| * T :=
    (mul_le_mul_of_nonneg_right (le_abs_self A) ht.1).trans
      (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _))
  refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by norm_num))
    ?_ (add_nonneg hx hm) (by positivity)
  nlinarith [mul_nonneg (abs_nonneg D) hx,mul_le_mul_of_nonneg_right (le_abs_self D) hy]

/-- The comparison constant can be fixed before the second velocity,
its pressure or viscosity are chosen. Only the initial curl needs to
obey a common bound. Both velocities may have nonzero spatial mean. -/
theorem Equation5.curl_stability (he : Equation5 v q σ T)
    (hv : SmoothVelocity v) (hq : Smooth q) (hT : 0 < T) (hσ : 0 ≤ σ)
    (hB : ∀ x, |curl v (0,x)| ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : Velocity} {p : Scalar} {τ : ℝ},
      SmoothVelocity u → Smooth p → 0 ≤ τ → Equation5 u p τ T →
      initialMean u = initialMean v → (∀ x, |curl u (0,x)| ≤ B) →
      ∀ t ∈ Icc 0 T, curlGap u v t ≤ C * (curlGap u v 0 + |σ - τ|) ∧
        ((τ = 0 → σ = 0) →
          curlGap u v t ≤ C * (curlGap u v 0 + mismatch σ τ * t)) := by
  let a := (2 * (|B| + 1))⁻¹
  have ha : 0 < a := by unfold a; positivity
  have hab : a * B ≤ 1/2 := by
    unfold a
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith [le_abs_self B]
  obtain ⟨hs,hb,hse⟩ := he.framed hv hq hT hσ hB ha hab
  obtain ⟨M,U,G,hM,hc⟩ := hse.stability hs (by norm_num) hT hσ
  let R := |1/a| * distanceBound
  have hR : 0 ≤ R := (biot_velocity (1/a)).nonneg
  let D := M * (1 + R * T) / a ^ 2
  let H := G ^ 2 / a ^ 2
  let C₁ := 3 * Real.exp (|M * R| * T) * (1 + |D|)
  let C₂ := 3 * Real.exp (|U * R| * T) * (1 + |H|)
  refine ⟨max C₁ C₂,lt_max_of_lt_left (by unfold C₁; positivity),?_⟩
  intro u p τ hu hp hτ he' hm hi t ht
  obtain ⟨hr,hu',hre⟩ := he'.framed hu hp hT hτ hi ha hab
  have h := hc hτ (by norm_num : (0 : ℝ) < 1/2) hr hre
  have hx := curlGap_nonneg u v 0
  have ht' := ht.1
  constructor
  · have hb' : 0 ≤ M * (1 + R * t) * |σ - τ| := by positivity
    have hl := framed_transfer hu hv hm ha hu' hb ht hb' (h.linear t ht)
    have hh : M * (1 + R * t) * |σ - τ| / a ^ 2 ≤ D * |σ - τ| := by
      unfold D
      rw [div_mul_eq_mul_div]
      gcongr
      exact ht.2
    exact hl.trans ((uniform_factor ht hx (abs_nonneg _) (by positivity) hh).trans
      (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (by positivity)))
  intro hz
  have hν := mismatch_nonneg σ hτ
  have hl := framed_transfer hu hv hm ha hu' hb ht (by positivity) (h.quadratic hz t ht)
  have hh : mismatch σ τ * G ^ 2 * t / a ^ 2 ≤ H * (mismatch σ τ * t) := by
    unfold H
    exact le_of_eq (by ring)
  exact hl.trans ((uniform_factor ht hx (by positivity) (by positivity) hh).trans
    (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (by positivity)))

end

end Fluid

end JabinWang
