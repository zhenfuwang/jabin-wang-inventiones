import Checks.RepulsionMarginalEntropy

/-!
# Matching linear upper and lower bounds on the variation of each marginal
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

variable (he : Orthonormal ℝ e) (hσ : 0 < σ)
    (hp : Proposition1Solution (fun _ => 1) ρ w e 0 0 (interaction j) σ σ T)

variable (hT : 0 < T)

private theorem mean_centered (hN : 0 < N) (hm : (∫ x, p x ∂base N d) = 1) (j : Fin d) :
    (∫ x, (p x - 1) * (1 - potential j x) ∂base N d) = -mean p (potential j) := by
  have hi := integrable_of_integral_eq_one hm
  have hu := potential_test (N := N) j
  have hv := (JointPeriodicTest.const 1).sub hu
  rw [show (fun x => (p x - 1) * (1 - potential j x)) =
      fun x => p x * (1 - potential j x) - (1 - potential j x) by funext x; ring,
    integral_sub (hv.weighted hi) hv.integral,integral_sub (integrable_const _) hu.integral,
    centered hN j]
  simp only [mul_sub,mul_one]
  rw [integral_sub hi (hu.weighted hi),hm]
  simp [mean]

include he hσ hp hT

theorem linear (hN : 1 < N) (hs : s ∈ Icc 0 T) (hk : 0 < k)
    (b : Fin k ↪ Fin N) :
    let m := marginalDensity (torusVolume d) b (ρ s)
    let D := eLpNorm (m - productDensity k (fun _ => 1)) 1 (base k d)
    ENNReal.ofReal (linearLower σ T * scale N k s) ≤ D ∧
      D ≤ ENNReal.ofReal (linearUpper T * scale N k s) := by
  intro m D
  obtain ⟨hi,hb⟩ := marginal_square_upper he hσ hp hT hN hs hk b
  have hm := marginalDensity_mass b (hp.mass s hs)
  have hv := (JointPeriodicTest.const 1).sub (potential_test (N := k) j)
  have hh := (signal_lower he hσ hp hN hs hk b).2
  have ht := scale_nonneg N hk hs.1
  have ha := linearUpper_pos T
  have hj : MemLp (m - fun _ => 1) 2 (base k d) := hi.sub (memLp_const 1)
  unfold D
  rw [show productDensity k (fun _ : Cell d => (1:ℝ)) = fun _ => 1 by
    funext x; simp [productDensity]]
  constructor
  · apply variation_of_moment hj hv.observable ht ha momentBound_pos hb (fourth_moment hk j)
    simp only [Pi.sub_apply]
    rw [mean_centered hk hm j, neg_sq, scale, mul_pow, ← mul_assoc]
    exact hh
  rw [eLpNorm_one_eq_lintegral_enorm,
    ← ofReal_integral_norm_eq_lintegral_enorm (hj.integrable (by norm_num))]
  exact ENNReal.ofReal_le_ofReal
    (le_of_sq_le_sq ((variation_square hj).trans hb) (mul_nonneg ha.le ht))

theorem linear_error (hN : 1 < N) (hs : s ∈ Icc 0 T) (hk : 0 < k) (hle : k ≤ N) :
    let D := marginalError (torusVolume d) k (ρ s) (fun _ => 1)
    ENNReal.ofReal (linearLower σ T * scale N k s) ≤ D ∧
      D ≤ ENNReal.ofReal (linearUpper T * scale N k s) :=
  ⟨(linear he hσ hp hT hN hs hk (Fin.castLEEmb hle)).1.trans (marginal_le_error _),
    iSup_le fun b => (linear he hσ hp hT hN hs hk b).2⟩

theorem linear_interval (hN : 1 < N) (hk : 0 < k) (hle : k ≤ N) :
    let D := intervalMarginalError k ρ (fun _ _ => 1) T
    D = essentialMarginalError k ρ (fun _ _ => 1) T ∧
    ENNReal.ofReal (linearLower σ T * scale N k T) ≤ D ∧
      D ≤ ENNReal.ofReal (linearUpper T * scale N k T) := by
  have ht := Set.right_mem_Icc.mpr hT.le
  exact ⟨interval_eq_essential hp k, (linear_error he hσ hp hT hN ht hk hle).1.trans
    (le_iSup₂_of_le T ht le_rfl), iSup₂_le fun s hs =>
      (linear_error he hσ hp hT hN hs hk hle).2.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (scale_mono N hk hs.2) (linearUpper_pos T).le))⟩

end Checks.Repulsion

end JabinWang
