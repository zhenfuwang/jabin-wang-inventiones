import JabinWang.RandomLabel
import JabinWang.WeightedImage
import JabinWang.ConfigurationShift
import JabinWang.ConfigurationActions
import JabinWang.InviscidSeparation

/-!
# Translation-invariant observations cannot detect a single biased particle
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ENNReal ContDiff

variable {N d : ℕ} {φ ψ : Config N d → ℝ} {u : Cell d → ℝ}

/-- Centering the weighted image at one particle. The averaging is in
the common translation direction, independently of the configuration. -/
theorem JointPeriodicTest.pair_site (hφ : JointPeriodicTest φ)
    (ht : ∀ z : Cell d, Function.Periodic φ (fun _ => z)) (i : Fin N)
    (hu : PeriodicTest u) :
    (∫ x, φ x * u (x i) ∂base N d) = (∫ x, φ x ∂base N d) * ∫ z, u z ∂torusVolume d := by
  have he (z : Cell d) : (∫ x, φ x * u (x i + z) ∂base N d) =
      ∫ x, φ x * u (x i) ∂base N d := by
    simpa only [ht z _,Pi.add_apply] using (hφ.mul (hu.configuration i)).integral_shift (fun _ => z)
  have hm : Measurable (fun z : Config N d × Cell d => u (z.1 i + z.2)) :=
    hu.1.continuous.measurable.comp (by fun_prop)
  have hb : BoundedObservable (fun z : Config N d × Cell d => u (z.1 i + z.2)) := by
    obtain ⟨C,hC⟩ := hu.bounded
    exact ⟨hm,C,fun _ => hC _⟩
  have hi : Integrable (Function.uncurry (fun x z => φ x * u (x i + z)))
      ((base N d).prod (torusVolume d)) :=
    hb.weighted (hφ.integral.comp_fst (torusVolume d))
  have ha (x : Config N d) : (∫ z, u (x i + z) ∂torusVolume d) = ∫ z, u z ∂torusVolume d := by
    simp_rw [add_comm (x i)]
    exact integral_cell_shift hu.2 _
  have hx := integral_integral_swap hi
  simp only [integral_const_mul,ha,integral_mul_const,he] at hx
  simpa using hx.symm

theorem JointPeriodicTest.pair_site_integrable (hφ : JointPeriodicTest φ)
    (ht : ∀ z : Cell d, Function.Periodic φ (fun _ => z)) (i : Fin N)
    (hu : Measurable u) (hi : Integrable u (torusVolume d)) :
    (∫ x, u (x i) * φ x ∂base N d) = (∫ x, φ x ∂base N d) * ∫ z, u z ∂torusVolume d := by
  let A := ∫ x, φ x ∂base N d
  have hx := measurePreserving_eval (fun _ : Fin N => torusVolume d) i
  obtain ⟨g,hg⟩ := exists_weightedImage hx.measurable hx.quasiMeasurePreserving.absolutelyContinuous
    hφ.integral
  have hz : g - (fun _ => A) =ᵐ[torusVolume d] 0 := by
    refine Inviscid.zero_of_periodic_tests (hg.integrable.sub (integrable_const A)) ?_
    intro f hf
    obtain ⟨hj,he⟩ := hg.pair hf.1.continuous.measurable (hφ.mul (hf.configuration i)).integral
    simp only [Pi.sub_apply,sub_mul]
    rw [integral_sub hj (hf.integrable.const_mul A),he,integral_const_mul]
    exact sub_eq_zero.mpr (hφ.pair_site ht i hf)
  have hj : Integrable (fun x => φ x * u (x i)) (base N d) := by
    simp_rw [mul_comm (φ _)]
    exact hφ.weighted (hx.integrable_comp_of_integrable hi)
  simp_rw [mul_comm (u _)]
  refine (hg.pair hu hj).2.symm.trans (Eq.trans ?_ (integral_const_mul A u))
  refine integral_congr_ae (hz.mono fun y hy => ?_)
  exact congrArg (· * u y) (sub_eq_zero.mp hy)

/-- The distribution of any smooth translation-invariant statistic is
unchanged in expectation by the bias. -/
theorem randomLabel_invariant (hN : 0 < N) (hu : Measurable u)
    (hm : (∫ x, u x ∂torusVolume d) = 1) (hφ : JointPeriodicTest φ)
    (ht : ∀ z : Cell d, Function.Periodic φ (fun _ => z)) :
    (∫ x, randomLabel N u x * φ x ∂base N d) = ∫ x, φ x ∂base N d := by
  have hi := integrable_of_integral_eq_one hm
  simp only [randomLabel,div_mul_eq_mul_div,Finset.sum_mul]
  rw [integral_div,integral_finset_sum]
  · simp [fun i => hφ.pair_site_integrable ht i hu hi,hm,hN.ne']
  · exact fun i _ => hφ.weighted
      ((measurePreserving_eval (fun _ : Fin N => torusVolume d) i).integrable_comp_of_integrable hi)

end JabinWang
