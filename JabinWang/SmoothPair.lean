import JabinWang.PairSobolev
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Separable tests for the pair estimate

A smooth spatial test with unit bounds can be multiplied by any
measurable time factor in the L² unit ball.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ContDiff

variable {d : ℕ} {g : (Fin 2 → Cell d) → ℝ}

theorem JointPeriodicTest.weak_pair (hg : JointPeriodicTest g) (j : Fin d) :
    WeakPartial volume g (jointPartial 0 j g) (Pi.single 0 (Pi.single j 1)) := by
  letI : (volume : Measure (Fin 2 → Cell d)).IsAddHaarMeasure := .mk
  intro ψ hψ hs
  let v : Fin 2 → Cell d := Pi.single 0 (Pi.single j 1)
  have hd : Continuous (fun x => fderiv ℝ g x v) :=
    (hg.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdψ : Continuous (fun x => fderiv ℝ ψ x v) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hd.mul hψ.continuous).integrable_of_hasCompactSupport hs.mul_left)
    ((hg.1.continuous.mul hdψ).integrable_of_hasCompactSupport (hs.fderiv_apply ℝ v).mul_left)
    ((hg.1.continuous.mul hψ.continuous).integrable_of_hasCompactSupport hs.mul_left)
    (hg.1.differentiable (by simp)) (hψ.differentiable (by simp))

theorem JointPeriodicTest.pair_slice (hg : JointPeriodicTest g)
    (hv : ∀ x, |g x| ≤ 1) (hd : ∀ x, ∑ j, jointPartial 0 j g x ^ 2 ≤ 1) (c : ℝ) :
    PairSlice (fun x => c * g x) (fun j x => c * jointPartial 0 j g x) |c| := by
  refine ⟨abs_nonneg c, hg.1.continuous.measurable.const_mul _,
    fun j => (partial_joint hg 0 j).1.continuous.measurable.const_mul _,
    fun a x => congrArg (c * ·) (hg.2.1 a x), ?_, ae_of_all _ fun x => ?_⟩
  · intro j ψ hψ hs
    simp only [mul_assoc, integral_const_mul, hg.weak_pair j ψ hψ hs, mul_neg]
  · rw [abs_mul, sq_abs]
    refine ⟨mul_le_of_le_one_right (abs_nonneg _) (hv x), ?_⟩
    simp only [mul_pow, ← Finset.mul_sum]
    exact mul_le_of_le_one_right (sq_nonneg _) (hd x)

theorem JointPeriodicTest.pair_sobolev (hg : JointPeriodicTest g)
    (hv : ∀ x, |g x| ≤ 1) (hd : ∀ x, ∑ j, jointPartial 0 j g x ^ 2 ≤ 1)
    {t : ℝ} {c : ℝ → ℝ} (hm : Measurable c) (hi : IntegrableOn (fun u => c u ^ 2) (Ioc 0 t))
    (hc : (∫ u in Ioc 0 t, c u ^ 2) ≤ 1) :
    PairSobolev (fun u x => c u * g x) (fun j u x => c u * jointPartial 0 j g x)
      (fun u => |c u|) t :=
  ⟨⟨(hm.comp measurable_fst).mul (hg.1.continuous.measurable.comp measurable_snd),
    fun j => (hm.comp measurable_fst).mul
      ((partial_joint hg 0 j).1.continuous.measurable.comp measurable_snd),
    continuous_abs.measurable.comp hm, by simpa only [sq_abs] using hi,
    ae_of_all _ fun u => hg.pair_slice hv hd (c u)⟩, by simpa only [sq_abs] using hc⟩

end JabinWang
