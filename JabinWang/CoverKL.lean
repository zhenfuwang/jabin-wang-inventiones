import JabinWang.CoverTests
import JabinWang.MarginalError

/-!
# Mean relative entropy and mean squared marginal error
-/

namespace JabinWang
open MeasureTheory Function Finset
open scoped ENNReal

variable {X ι : Type*} [Fintype ι] {N k m : ℕ}
  {A : ι → Fin k ↪ Fin N}
variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {p : (Fin N → X) → ℝ} {r : X → ℝ}

/-- Relative entropy version of the uniform cover inequality. It
controls the mean of the marginal entropies, with no permutation
invariance of the joint density. All entropies are normalized by
their respective particle counts. -/
theorem LabelCover.sum_KL (hA : LabelCover A m) (hm : 0 < m) (hN : 0 < N) (hk : 0 < k)
    (hp : ∀ᵐ x ∂Measure.pi (fun _ => μ), 0 ≤ p x)
    (hn : (∫ x, p x ∂Measure.pi fun _ => μ) = 1)
    (hMp : Measurable p) (hr : ∀ y, 0 < r y) (hMr : Measurable r) (hR : ∫ y, r y ∂μ = 1) :
    (∑ a, particleKL μ (marginalDensity μ (A a) p) r) ≤
      Fintype.card ι * particleKL μ p r := by
  have hc : 0 < Fintype.card ι := by
    have hs : 0 < Fintype.card ι * k := hA.count.symm ▸ Nat.mul_pos hN hm
    exact Nat.pos_of_mul_pos_right hs
  by_cases hfin : particleKL μ p r = ∞
  · rw [hfin,ENNReal.mul_top (Nat.cast_pos.mpr hc).ne']
    exact le_top
  let ν := μ.withDensity (fun x => ENNReal.ofReal (r x))
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_withDensity_of_mass (fun x => (hr x).le) hR
  let U := {φ : (Fin k → X) → ℝ // BoundedObservable φ}
  let g (i : ι) (φ : U) :=
    ((∫ y, marginalDensity μ (A i) p y * φ.val y ∂Measure.pi fun _ => μ) -
      logMoment (Measure.pi fun _ => ν) φ.val) / k
  let z : U := ⟨fun _ => 0,measurable_const,0,fun _ => le_of_eq (abs_zero)⟩
  let B := (Fintype.card ι : ℝ) * (particleKL μ p r).toReal
  have he : ENNReal.ofReal B = Fintype.card ι * particleKL μ p r := by
    unfold B
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast,ENNReal.ofReal_toReal hfin]
  rw [← he]
  refine sum_dual_le univ g _ z (fun i => ?_) (fun i b hb => ?_) B
    (fun u => hA.test_sum hm hN hk hp hn hr hMr hR hfin (fun i => (u i).property))
  · simp [g,z,logMoment]
  apply particleKL_le_of_log_tests hk (marginalDensity_nonneg (A i) hp)
    (marginalDensity_mass (A i) hn) (measurable_marginalDensity μ (A i) hMp) hr hMr hR
  intro φ hφ
  have hu := (div_le_iff₀ (Nat.cast_pos.mpr hk : (0 : ℝ) < k)).mp (hb ⟨φ,hφ⟩)
  rw [mul_comm b] at hu
  exact sub_le_iff_le_add.mp hu

/-- Each L¹ norm is taken before averaging. Opposite deviations of
different labels cannot cancel in this inequality. -/
theorem LabelCover.sum_error_sq (hA : LabelCover A m) (hm : 0 < m) (hN : 0 < N) (hk : 0 < k)
    (hp : ∀ᵐ x ∂Measure.pi (fun _ => μ), 0 ≤ p x)
    (hn : (∫ x, p x ∂Measure.pi fun _ => μ) = 1)
    (hMp : Measurable p) (hr : ∀ y, 0 < r y) (hMr : Measurable r) (hR : ∫ y, r y ∂μ = 1) :
    (∑ a, eLpNorm (marginalDensity μ (A a) p - productDensity k r) 1
      (Measure.pi fun _ => μ) ^ 2) ≤ Fintype.card ι * (2 * k * particleKL μ p r) := by
  have hb (a) := particleKL_pinsker hk (marginalDensity_nonneg (A a) hp)
    (marginalDensity_mass (A a) hn) (measurable_marginalDensity μ (A a) hMp) hr hMr hR
  refine (sum_le_sum (s := univ) fun a _ => hb a).trans ?_
  rw [← mul_sum,mul_left_comm (Fintype.card ι : ℝ≥0∞)]
  exact mul_le_mul_of_nonneg_left (hA.sum_KL hm hN hk hp hn hMp hr hMr hR) (zero_le _)

end JabinWang
