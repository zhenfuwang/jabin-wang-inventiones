import JabinWang.GaussianUpper
import JabinWang.EmpiricalTest

/-!
# The optimal constant in Proposition 3 for each subcritical tilt
-/

namespace JabinWang
open MeasureTheory Finset Real ProbabilityTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {N : ℕ}
  {φ : X → ℝ} {a : ℝ}

/-- The Gaussian upper constant for a bounded empirical test, valid for
every subcritical coefficient. -/
theorem proposition3_subcritical (hN : 0 < N) (hφ : Measurable φ) (hb : ∀ᵐ x ∂μ, |φ x| ≤ 1)
    (ha : 0 ≤ a) (hs : a < 1 / 2) :
    Integrable (fun x : Fin N → X => exp (a * N * empiricalGap μ φ x ^ 2))
        (Measure.pi fun _ => μ) ∧
      (∫ x : Fin N → X, exp (a * N * empiricalGap μ φ x ^ 2) ∂Measure.pi fun _ => μ) ≤
        1 / √(1 - 2 * a) := by
  let ψ (x : X) := if |φ x| ≤ 1 then φ x else 0
  have hp : ∀ x, |ψ x| ≤ 1 := by
    intro x
    unfold ψ
    split
    · assumption
    norm_num
  have hψ : BoundedObservable ψ :=
    ⟨Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hφ)
      measurable_const) hφ measurable_const,1,hp⟩
  let m := Measure.pi (fun _ : Fin N => μ)
  have he : ψ =ᵐ[μ] φ := hb.mono fun _ hx => if_pos hx
  have hn := (Nat.cast_pos.mpr hN : 0 < (N : ℝ))
  have hh : (fun x : Fin N → X => exp (a / N * centeredSampleSum μ ψ x ^ 2)) =ᵐ[m]
      (fun x => exp (a * N * empiricalGap μ φ x ^ 2)) := by
    have hx := ae_all_iff.mpr fun i : Fin N =>
      (measurePreserving_eval (fun _ : Fin N => μ) i).quasiMeasurePreserving.ae he
    filter_upwards [hx] with x hx
    rw [centeredSampleSum_eq hN x hψ.measurable,empiricalGap,integral_congr_ae he,
      integral_empirical x hφ,integral_empirical x hψ.measurable]
    simp_rw [hx]
    congr 1
    field_simp
  have hf : BoundedObservable (centeredSampleSum (N := N) μ ψ) :=
    (hψ.sub_const (∫ y, ψ y ∂μ)).tensorSum N
  refine ⟨((((hf.pow 2).const_mul (a / N)).exponential.integrable m).congr hh),?_⟩
  rw [← integral_congr_ae hh]
  have ht : 2 * (a / (N : ℝ)) * N = 2 * a := by field_simp
  have hm (t : ℝ) : evenMoment m (centeredSampleSum μ ψ) t ≤ exp (N * t ^ 2 / 2) := by
    have hu := centeredSampleSum_mgf N hψ.measurable (ae_of_all μ hp)
    have hv := (hu (-t)).2
    rw [neg_sq] at hv
    unfold evenMoment m
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      ((add_le_add (hu t).2 hv).trans_eq (by ring))
  simpa only [ht] using exp_square_le_even hf (by positivity : 0 ≤ a / (N : ℝ))
    (by rw [ht]; linarith : 2 * (a / (N : ℝ)) * N < 1) hm

end JabinWang
