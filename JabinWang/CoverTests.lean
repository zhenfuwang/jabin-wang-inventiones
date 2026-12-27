import JabinWang.LabelCover
import JabinWang.FiniteDual

/-!
# A simultaneous entropy test for the marginals in a uniform cover
-/

namespace JabinWang
open MeasureTheory Function Finset
open scoped ENNReal

variable {X ι : Type*} [Fintype ι] {N k m : ℕ}
  {A : ι → Fin k ↪ Fin N}
variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {p : (Fin N → X) → ℝ} {r : X → ℝ}

private theorem combine {C N k m H E L : ℝ} (hk : 0 < k) (hm : 0 < m) (hc : C * k = N * m)
    (hu : E / m ≤ N * H + L / m) : (E - L) / k ≤ C * H := by
  have hb := (div_le_iff₀ hm).mp hu
  rw [add_mul,div_mul_cancel₀ _ hm.ne'] at hb
  rw [div_le_iff₀ hk,sub_le_iff_le_add,mul_right_comm C H k,hc,mul_right_comm N m H]
  exact hb

/-- The test functions are independent choices for each of the marginals.
They need not be translates of a single test function. -/
theorem LabelCover.test_sum (hA : LabelCover A m) (hm : 0 < m) (hN : 0 < N) (hk : 0 < k)
    (hp : ∀ᵐ x ∂Measure.pi (fun _ => μ), 0 ≤ p x)
    (hn : (∫ x, p x ∂Measure.pi fun _ => μ) = 1)
    (hr : ∀ y, 0 < r y) (hMr : Measurable r) (hR : ∫ y, r y ∂μ = 1)
    (hf : particleKL μ p r ≠ ∞)
    {φ : ι → (Fin k → X) → ℝ} (hφ : ∀ i, BoundedObservable (φ i)) :
    let ν := μ.withDensity (fun x => ENNReal.ofReal (r x))
    (∑ i, ((∫ y, marginalDensity μ (A i) p y * φ i y ∂Measure.pi fun _ => μ) -
      logMoment (Measure.pi fun _ => ν) (φ i)) / k) ≤ Fintype.card ι * (particleKL μ p r).toReal := by
  intro ν
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_withDensity_of_mass (fun x => (hr x).le) hR
  let f (i : ι) (x : Fin N → X) := φ i (x ∘ A i)
  have hb (i) : BoundedObservable (f i) := (hφ i).projection (A i)
  have ht := particleKL_log_test hN hp hn hr hMr hR hf (BoundedObservable.sum_div hb m)
  have he := logMoment_cover ν hm hA hb
    (fun i j hj x y => congrArg (φ j) (observing_update hj x y))
  have hu := ht.trans (add_le_add le_rfl he)
  have hi i := (hb i).weighted (integrable_of_integral_eq_one hn)
  have hg i : logMoment (Measure.pi fun _ => ν) (f i) =
      logMoment (Measure.pi fun _ => ν) (φ i) := logMoment_projection ν (A i) (hφ i)
  simp only [← mul_div_assoc,mul_sum,integral_div,integral_finset_sum univ (fun i _ => hi i),hg] at hu
  simp only [← sum_div,sum_sub_distrib,fun i => marginalDensity_test (A i) hn (hφ i)]
  exact combine (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hm) (by exact_mod_cast hA.count) hu

end JabinWang
