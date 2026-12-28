import JabinWang.FormShift
import JabinWang.JointMollifier

/-!
# Preservation of quadratic bounds by periodic smoothing
-/

namespace JabinWang

open MeasureTheory Real Filter Set
open scoped ENNReal Topology ContDiff

variable {d : ℕ} {k g f φ : Cell d → ℝ} {p r A B C ε : ℝ}

open EnergyTest

theorem FormBound.average_test (h : FormBound k C)
    (hφ : PeriodicTest φ) (n : ℕ) :
    (∫ x, |k x| * smoothSeq volume (fun x => φ x ^ 2) n x ∂torusVolume d) ≤
      C * cost φ := by
  have ht := square_test hφ
  have hm := torusMollifier_test d n
  let u := fun z : Cell d × Cell d => |k z.1| * (φ (z.1+z.2) ^ 2 * torusMollifier d n z.2)
  have hi : Integrable u ((torusVolume d).prod (torusVolume d)) := by
    obtain ⟨M,hM⟩ := ht.bounded
    have hx := (h.integrable.abs.mul_prod hm.integrable).bdd_mul
      (ht.1.continuous.measurable.comp (measurable_fst.add measurable_snd)).aestronglyMeasurable
      ⟨M,fun _ => hM _⟩
    exact hx.congr (ae_of_all _ fun z => by simp only [u,Function.comp_apply]; ring)
  simp_rw [smoothSeq_translate ht.integrable ht.2,← integral_const_mul]
  refine (integral_integral_swap hi).le.trans ?_
  have he : (∫ y, C * cost φ * torusMollifier d n y ∂torusVolume d) = C * cost φ := by
    rw [integral_const_mul,PeriodicFlow.torus_mass,mul_one]
  refine le_trans (integral_mono hi.integral_prod_right (hm.integrable.const_mul _) ?_) he.le
  intro y
  change (∫ x, u (x,y) ∂torusVolume d) ≤ _
  simp only [u,← mul_assoc,integral_mul_const]
  have hb := h.test _ (hφ.shift y)
  rw [cost_shift hφ] at hb
  exact mul_le_mul_of_nonneg_right hb (torus_mollifier_nonneg _ _)

theorem FormBound.smooth (h : FormBound k C)
    (hp : ∀ b : Fin d → ℤ, Function.Periodic k (fun i => (b i : ℝ)))
    (n : ℕ) : FormBound (smoothSeq volume k n) C := by
  have ht := periodic_smoothing h.integrable hp n
  have hu (b : Fin d → ℤ) : Function.Periodic (fun y => |k y|) (fun i => (b i : ℝ)) :=
    fun y => congrArg abs (hp b y)
  have hv := periodic_smoothing h.integrable.abs hu n
  refine ⟨h.nonneg,ht.integrable,fun φ hφ => ?_⟩
  have hh := square_test hφ
  have hb := h.average_test hφ n
  rw [smoothSeq_torus_swap h.integrable.abs hu hh.integrable hh.2] at hb
  refine le_trans ?_ hb
  simp_rw [mul_comm (φ _ ^ 2)]
  exact integral_mono (hh.integrable_mul_right ht.integrable.abs)
    (hh.integrable_mul_right hv.integrable)
    fun x => mul_le_mul_of_nonneg_right (abs_smooth_torus h.integrable hp n x) (sq_nonneg _)

end JabinWang
