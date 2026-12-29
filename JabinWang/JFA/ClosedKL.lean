import JabinWang.JFA.VacuumDual
import JabinWang.JFA.WeakContinuity
import JabinWang.EntropyTestContinuity

/-!
# Closing a KL estimate at exceptional times

The densities may vanish and the base measure may be infinite. Compact
smooth tests suffice by mollification and exhaustion. The proof applies
to probability measures on a closed interval with continuous test
pairings. It never takes a real part of a potentially infinite entropy
without first establishing finiteness.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
noncomputable section

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y]
  {m ν : Measure Y} {T t B : ℝ} {p q : Y → ℝ}

theorem compact_approximation [ν.IsAddHaarMeasure] {φ : Y → ℝ} (hm : Measurable φ)
    (hb : ∀ x, |φ x| ≤ B) :
    ∃ ψ : ℕ → Y → ℝ, (∀ n, ContDiff ℝ ∞ (ψ n) ∧ HasCompactSupport (ψ n)) ∧
      (∀ n x, |ψ n x| ≤ B) ∧ ∀ᵐ x ∂ν, Tendsto (fun n => ψ n x) atTop (𝓝 (φ x)) := by
  have hi : LocallyIntegrable φ ν := (locallyIntegrable_const B).mono hm.aestronglyMeasurable
    (ae_of_all _ fun x => (hb x).trans (le_abs_self _))
  refine ⟨fun n => radial n * smoothAt ν (level_pos n) φ,
    fun n => ⟨(radial_smooth n).mul (smoothAt_smooth _ hi),(radial_compact n).mul_right⟩,
    fun n x => ?_,?_⟩
  · dsimp only [Pi.mul_apply]
    rw [abs_mul,abs_of_nonneg (radial_mem n x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (radial_mem n x).2).trans
      (smoothAt_bound (μ := ν) (f := φ) (B := B) (level_pos n) x fun y _ => hb y)
  · filter_upwards [smoothAt_lebesgue level_pos level_limit hi] with x hx
    have h := hx (fun _ => x) (fun n => by simp [mul_nonneg (by norm_num : (0:ℝ) ≤ 3)
      (level_pos n).le])
    simpa only [Pi.mul_apply,one_mul] using (radial_limit x).mul h

theorem kl_of_compact_tests [ν.IsAddHaarMeasure] (hac : m ≪ ν) (hp : Density m p)
    (hq : Density m q)
    (h : ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → entropyTest m p q φ ≤ B) :
    densityKL m p q ≠ ⊤ ∧ (densityKL m p q).toReal ≤ B := by
  refine kl_of_tests hp hq ?_
  rintro φ hm ⟨C,hC⟩
  obtain ⟨ψ,hψ,hb,hl⟩ := compact_approximation (ν := ν) hm hC
  refine le_of_tendsto (tendsto_entropyTest hp.mass hq.mass
    (fun n => (hψ n).1.continuous.measurable) hb (hac.ae_le hl)) ?_
  exact Eventually.of_forall fun n => h _ (hψ n).1 (hψ n).2

variable {P Q : ℝ → Y → ℝ} {A : ℝ → ℝ}

omit [FiniteDimensional ℝ Y] in
theorem TestContinuity.dual (hP : TestContinuity m P T) (hQ : TestContinuity m Q T)
    (hp : DensityPath m P T) (hq : DensityPath m Q T)
    {φ : Y → ℝ} (hd : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    ContinuousOn (fun s => entropyTest m (P s) (Q s) φ) (Icc 0 T) := by
  let g : Y → ℝ := fun x => Real.exp (φ x) - 1
  have hg : ContDiff ℝ ∞ g := hd.exp.sub contDiff_const
  have hc : HasCompactSupport g :=
    hs.comp_left (g := fun y => Real.exp y - 1) (by simp)
  refine ((hP.spatial hp hd hs).sub (hQ.spatial hq hg hc)).congr ?_
  intro s hs'
  have hqs := hq.density s hs'
  haveI := hqs.probability
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hd.continuous
  have hi := (hqs.weighted (fun x => Real.exp (φ x))).mp
    (Integrable.of_bound hd.continuous.measurable.exp.aestronglyMeasurable (Real.exp C)
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (Real.exp_pos _).le]
                               exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hC x))))
  simp only [entropyTest,g, mul_sub,mul_one]
  rw [integral_sub hi hqs.integrable,hqs.mass]
  ring

/-- Extension of a finite a.e. KL bound to every trace, even if one
density vanishes on a set of positive base measure. -/
theorem kl_closed [ν.IsAddHaarMeasure] (hac : m ≪ ν) (hT : 0 < T)
    (hp : DensityPath m P T) (hq : DensityPath m Q T)
    (hP : TestContinuity m P T) (hQ : TestContinuity m Q T)
    (hA : ContinuousOn A (Icc 0 T))
    (h : ∀ᵐ s ∂volume.restrict (Icc 0 T), densityKL m (P s) (Q s) ≠ ⊤ ∧
      (densityKL m (P s) (Q s)).toReal ≤ A s) (ht : t ∈ Icc 0 T) :
    densityKL m (P t) (Q t) ≠ ⊤ ∧ (densityKL m (P t) (Q t)).toReal ≤ A t := by
  refine kl_of_compact_tests hac (hp.density t ht) (hq.density t ht) fun φ hd hs => ?_
  refine le_of_ae_le_Icc hT (hP.dual hQ hp hq hd hs).lowerSemicontinuousOn hA ?_ t ht
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hd.continuous
  filter_upwards [h,ae_restrict_mem measurableSet_Icc] with s hh hst
  exact (test_of_kl (hp.density s hst) (hq.density s hst) hh.1 hd.continuous.measurable
    ⟨C,hC⟩).trans hh.2

end
end JabinWang.JFA
