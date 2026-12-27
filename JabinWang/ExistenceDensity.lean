import JabinWang.ExistenceInitial
import JabinWang.ExistenceLaw
import JabinWang.ParticleVersion

/-!
# Inserting the initial density on the time-zero face
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {N d : ℕ} {T s : ℝ}

noncomputable def density (P : Initial N d) (v : Population N d T) (t : ℝ) (x : Config N d) :=
  if t = 0 then P.p x else v.p (t,x)

variable (P : Initial N d) (v : Population N d T)

theorem density_initial : density P v 0 = P.p := by
  ext x
  simp [density]

theorem density_positive_time (ht : 0 < s) : density P v s = fun x => v.p (s,x) := by
  ext x
  simp [density, ht.ne']

theorem density_measurable : Measurable (Function.uncurry (density P v)) :=
  Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    (P.measurable.comp measurable_snd) v.measurable

theorem density_ae (s : ℝ) :
    ∀ᵐ z ∂region N d s, density P v z.1 z.2 = v.p z := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
    with z hz
  exact congrFun (density_positive_time P v hz.1) z.2

theorem density_law (s : ℝ) : particleLaw (base N d) (density P v) s = law v s := by
  apply withDensity_congr_ae
  filter_upwards [density_ae P v s] with z hz using congrArg ENNReal.ofReal hz

theorem density_probability
    (hm : ∀ᵐ t ∂volume.restrict (Ioc 0 T), (∫ x, v.p (t,x) ∂base N d) = 1) :
    ProbabilityData (density P v) T := by
  refine ⟨density_measurable P v, ?_, ?_⟩
  · rw [density_initial]
    exact ⟨P.nonneg,P.mass⟩
  rw [← restrict_Ioc_eq_restrict_Icc]
  filter_upwards [hm, ae_restrict_mem measurableSet_Ioc] with t ht ht'
  rw [density_positive_time P v ht'.1]
  exact ⟨ae_of_all _ fun _ => v.nonneg _, ht⟩

end JabinWang.Existence
