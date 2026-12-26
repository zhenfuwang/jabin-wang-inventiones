import JabinWang.CyclicMarginal
import JabinWang.ParticleDual

/-!
# Equation (12) for arbitrary finite marginals

A uniform cover by cyclic shifts gives the exact comparison between
relative entropies per particle. Without cyclic invariance the same
argument applies to the density averaged over the shifts.
-/

namespace JabinWang
open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {N k : ℕ} {p : (Fin N → X) → ℝ} {m : (Fin k → X) → ℝ} {r : X → ℝ}

private theorem cover_cancel {N k H M B : ℝ} (hn : 0 < N) (hk : 0 < k)
    (hu : N * M / k ≤ N * H + N * B / k) : M ≤ k * H + B := by
  apply (mul_le_mul_iff_right₀ (div_pos hn hk)).mp
  calc
    _ = N * M / k := by ring
    _ ≤ _ := hu
    _ = _ := by field_simp

variable [NeZero N]

theorem particleKL_le_of_cyclic_test (hk : 0 < k) (a : Fin k ↪ Fin N)
    (hp : ∀ᵐ x ∂Measure.pi (fun _ => μ), 0 ≤ p x)
    (hn : (∫ x, p x ∂Measure.pi fun _ => μ) = 1)
    (hm : ∀ᵐ x ∂Measure.pi (fun _ => μ), 0 ≤ m x)
    (hM : (∫ x, m x ∂Measure.pi fun _ => μ) = 1) (hMm : Measurable m)
    (hr : ∀ y, 0 < r y) (hMr : Measurable r) (hR : ∫ y, r y ∂μ = 1)
    (htest : ∀ φ, BoundedObservable φ →
      (∫ x, p x * cyclicTest a φ x ∂Measure.pi fun _ => μ) =
        N * (∫ y, m y * φ y ∂Measure.pi fun _ => μ) / k) :
    particleKL μ m r ≤ particleKL μ p r := by
  by_cases hfin : particleKL μ p r = ∞
  · exact hfin.symm ▸ le_top
  have hN := Nat.pos_of_ne_zero (NeZero.ne N)
  haveI := isProbabilityMeasure_withDensity_of_mass (fun x => (hr x).le) hR
  refine le_trans (particleKL_le_of_log_tests hk hm hM hMm hr hMr hR ?_)
    (ENNReal.ofReal_toReal hfin).le
  intro φ hφ
  have hh := particleKL_log_test hN hp hn hr hMr hR hfin (hφ.cyclic a)
  rw [htest φ hφ] at hh
  exact cover_cancel (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr hk)
    (hh.trans (add_le_add le_rfl (logMoment_cyclic _ hk a hφ)))

/-- The averaged inequality requires no symmetry of the joint law. -/
theorem cyclicMarginalKL_le (hk : 0 < k) (a : Fin k ↪ Fin N)
    (hp : ∀ᵐ x ∂Measure.pi (fun _ => μ), 0 ≤ p x)
    (hn : (∫ x, p x ∂Measure.pi fun _ => μ) = 1) (hMp : Measurable p)
    (hr : ∀ y, 0 < r y) (hMr : Measurable r) (hR : ∫ y, r y ∂μ = 1) :
    particleKL μ (cyclicMarginal μ a p) r ≤ particleKL μ p r :=
  particleKL_le_of_cyclic_test hk a hp hn (cyclicMarginal_nonneg a hp)
    (cyclicMarginal_mass a hn) (measurable_cyclicMarginal μ a hMp) hr hMr hR
    (fun _ => cyclicMarginal_test a hn)

/-- Cyclic invariance already gives (12) for any choice of distinct labels. -/
theorem CyclicDensity.marginalKL_le (h : CyclicDensity μ p) (hk : 0 < k) (a : Fin k ↪ Fin N)
    (hp : ∀ᵐ x ∂Measure.pi (fun _ => μ), 0 ≤ p x)
    (hn : (∫ x, p x ∂Measure.pi fun _ => μ) = 1) (hMp : Measurable p)
    (hr : ∀ y, 0 < r y) (hMr : Measurable r) (hR : ∫ y, r y ∂μ = 1) :
    particleKL μ (marginalDensity μ a p) r ≤ particleKL μ p r :=
  particleKL_le_of_cyclic_test hk a hp hn (marginalDensity_nonneg a hp)
    (marginalDensity_mass a hn) (measurable_marginalDensity μ a hMp) hr hMr hR
    (fun _ => h.marginal_test a hn)

omit [NeZero N] in
/-- Equation (12) for an exchangeable joint density and a product law. -/
theorem ExchangeableDensity.marginalKL_le (h : ExchangeableDensity μ p) (hk : 0 < k)
    (a : Fin k ↪ Fin N)
    (hp : ∀ᵐ x ∂Measure.pi (fun _ => μ), 0 ≤ p x)
    (hn : (∫ x, p x ∂Measure.pi fun _ => μ) = 1) (hMp : Measurable p)
    (hr : ∀ y, 0 < r y) (hMr : Measurable r) (hR : ∫ y, r y ∂μ = 1) :
    particleKL μ (marginalDensity μ a p) r ≤ particleKL μ p r := by
  haveI : NeZero N := ⟨((Nat.zero_le _).trans_lt (a ⟨0, hk⟩).isLt).ne'⟩
  exact h.cyclic.marginalKL_le hk a hp hn hMp hr hMr hR

end JabinWang
