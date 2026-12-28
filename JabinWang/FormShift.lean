import JabinWang.FormApproximation
import JabinWang.TorusMollifier

/-!
# Translation invariance of the periodic test energy and averaging kernel
-/

namespace JabinWang

open MeasureTheory Real Filter Set
open scoped ENNReal Topology ContDiff

variable {d : ℕ} {k g f φ : Cell d → ℝ} {p r A B C ε : ℝ}

theorem EnergyTest.cost_shift (hφ : PeriodicTest φ) (a : Cell d) :
    EnergyTest.cost (fun x => φ (x + a)) = EnergyTest.cost φ := by
  rw [cost_eq (hφ.shift a),cost_eq hφ,integral_cell_shift (square_test hφ).2]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => by
    rw [cellPartial_shift,integral_cell_shift (square_test (hφ.partial j)).2])

theorem periodic_smoothing (hi : Integrable k (torusVolume d))
    (hp : ∀ b : Fin d → ℤ, Function.Periodic k (fun i => (b i : ℝ))) (n : ℕ) :
    PeriodicTest (smoothSeq volume k n) :=
  ⟨smoothSeq_smooth (periodic_locallyIntegrable hp hi) n,fun a => smoothSeq_periodic (hp a) n⟩

theorem torus_mollifier_nonneg (n : ℕ) (x : Cell d) :
    0 ≤ torusMollifier d n x :=
  tsum_nonneg fun _ => (smallBump (Cell d) n).nonneg_normed _

theorem smoothSeq_translate (hi : Integrable k (torusVolume d))
    (hp : ∀ b : Fin d → ℤ, Function.Periodic k (fun i => (b i : ℝ)))
    (n : ℕ) (x : Cell d) :
    smoothSeq volume k n x = ∫ y, k (x+y) * torusMollifier d n y ∂torusVolume d := by
  let u := fun y => k y * torusMollifier d n (y-x)
  have hu (b : Fin d → ℤ) : Function.Periodic u (fun i => (b i : ℝ)) := by
    intro y
    simp only [u,hp b y,add_sub_right_comm y,(torusMollifier_test d n).2 b (y-x)]
  rw [smoothSeq_eq_torus hi hp]
  exact (integral_cell_shift hu x).symm.trans (integral_congr_ae
    (ae_of_all _ fun y => by simp [u,add_comm y x]))

theorem abs_smooth_torus (hi : Integrable k (torusVolume d))
    (hp : ∀ b : Fin d → ℤ, Function.Periodic k (fun i => (b i : ℝ)))
    (n : ℕ) (x : Cell d) :
    |smoothSeq volume k n x| ≤ smoothSeq volume (fun y => |k y|) n x := by
  have hu (b : Fin d → ℤ) : Function.Periodic (fun y => |k y|) (fun i => (b i : ℝ)) :=
    fun y => congrArg abs (hp b y)
  rw [smoothSeq_eq_torus hi hp,smoothSeq_eq_torus hi.abs hu]
  exact abs_integral_le_integral_abs.trans_eq
    (integral_congr_ae (ae_of_all _ fun y => by
      simp only [abs_mul,abs_of_nonneg (torus_mollifier_nonneg _ _)]))

end JabinWang
