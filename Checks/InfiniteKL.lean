import JabinWang.DensityKL

/-!
# Divergent relative entropy of strictly positive densities

On the natural numbers give the first law geometric masses p and the
second law masses proportional to p exp(-1/p). The log ratio multiplied
by p differs from the constant one by an integrable function. This
checks the infinite branch of the KL formula even with full support.
-/

namespace JabinWang.Checks
open MeasureTheory
open scoped ENNReal

private theorem integral_count_of_nonneg {p : ℕ → ℝ}
    (hp : ∀ n, 0 ≤ p n) (hs : Summable p) :
    (∫ n, p n ∂Measure.count) = ∑' n, p n := by
  have hi : Integrable p Measure.count :=
    integrable_count_iff.mpr (by simpa only [Real.norm_of_nonneg (hp _)] using hs)
  rw [integral_countable' hi]
  simp [measureReal_def]

theorem divergent_densityKL :
    ∃ p q : ℕ → ℝ, (∀ n, 0 < p n) ∧ (∀ n, 0 < q n) ∧
      (∫ n, p n ∂Measure.count) = 1 ∧ (∫ n, q n ∂Measure.count) = 1 ∧
      densityKL Measure.count p q = ∞ ∧
      (∫ n, p n * Real.log (p n / q n) ∂Measure.count) = 0 := by
  let p := fun n : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n
  let a := fun n => p n * Real.exp (-(p n)⁻¹)
  let Z := ∑' n, a n
  let q := fun n => a n / Z
  have hp (n) : 0 < p n := by unfold p; positivity
  have ha (n) : 0 < a n := mul_pos (hp n) (Real.exp_pos _)
  have hp' : HasSum p 1 := by
    convert (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).mul_left (1 / 2) using 1
    norm_num
  have ha' : Summable a := by
    refine Summable.of_nonneg_of_le (fun n => (ha n).le) (fun n => ?_) hp'.summable
    exact mul_le_of_le_one_right (hp n).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_pos.mpr (hp n)).le))
  have hZ : 0 < Z := ha'.tsum_pos (fun n => (ha n).le) 0 (ha 0)
  have hq (n) : 0 < q n := div_pos (ha n) hZ
  have hm : (∫ n, p n ∂Measure.count) = 1 :=
    (integral_count_of_nonneg (fun n => (hp n).le) hp'.summable).trans hp'.tsum_eq
  have hn : (∫ n, q n ∂Measure.count) = 1 := by
    unfold q
    rw [integral_div, integral_count_of_nonneg (fun n => (ha n).le) ha']
    exact div_self hZ.ne'
  have hdiv : ¬ Integrable (fun n => p n * Real.log (p n / q n)) Measure.count := by
    intro hi
    have hone : Integrable (fun _ : ℕ => (1 : ℝ)) Measure.count := by
      refine (hi.sub ((integrable_of_integral_eq_one hm).mul_const (Real.log Z))).congr
        (ae_of_all _ fun n => ?_)
      simp only [Pi.sub_apply]
      rw [Real.log_div (hp n).ne' (hq n).ne',
        show Real.log (q n) = _ from Real.log_div (ha n).ne' hZ.ne',
        show Real.log (a n) = _ from Real.log_mul (hp n).ne' (Real.exp_pos _).ne', Real.log_exp]
      have hne := (hp n).ne'
      field_simp
      ring
    simp [integrable_count_iff, summable_const_iff] at hone
  have he := densityKL_formula (ae_of_all _ fun n => (hp n).le) (ae_of_all _ hq) hm hn
  exact ⟨p, q, hp, hq, hm, hn, not_ne_iff.mp (mt he.1.mp hdiv), integral_undef hdiv⟩

end JabinWang.Checks
