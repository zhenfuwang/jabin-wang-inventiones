import Checks.LabelShear

/-!
# A positive density correlating two selected particle labels
-/

namespace JabinWang
namespace Checks.Labels
open MeasureTheory Set Real
open scoped ENNReal RealInnerProductSpace

variable {N : ℕ}

noncomputable def mode (a : Fin 2 ↪ Fin N) (x : Fin N → Cell 2) :=
  cosinePotential 1 (x (a 0) - x (a 1))

noncomputable def initial (a : Fin 2 ↪ Fin N) (x : Fin N → Cell 2) := 1 + 9 / 10 * mode a x

variable (a : Fin 2 ↪ Fin N)

theorem mode_test : JointPeriodicTest (mode a) := (cosine_pair 1).pair_test (a 0) (a 1)

theorem mode_abs (x) : |mode a x| ≤ 1 := abs_cos_le_one _

theorem initial_test : JointPeriodicTest (initial a) :=
  joint_of_periodic (contDiff_const.add (contDiff_const.mul (mode_test a).1))
    (fun b x => by simp only [initial,(mode_test a).2.1 b x])

theorem initial_pos (x) : 0 < initial a x := by
  unfold initial
  linarith [(abs_le.mp (mode_abs a x)).1]

theorem mode_mean :
    ∫ x, mode a x ∂Measure.pi (fun _ => torusVolume 2) = 0 := by
  apply (cosine_pair (1 : Fin 2)).pair_mean _ (a.injective.ne (by decide : (1 : Fin 2) ≠ 0))
  simpa [repulsiveCosine,integral_neg] using repulsive_mean (1 : Fin 2)

theorem mode_second :
    ∫ x, mode a x ^ 2 ∂Measure.pi (fun _ => torusVolume 2) = 1 / 2 := by
  let W := fun x => cosinePotential (1 : Fin 2) x ^ 2 - 1 / 2
  have hc := cosine_pair (1 : Fin 2)
  have hw : PairPotential W := by
    refine ⟨⟨(hc.test.1.pow 2).sub contDiff_const,fun b x => ?_⟩,fun x => ?_⟩
    · simp only [W,hc.test.2 b x]
    simp only [W,hc.even]
  have hm : (∫ x, W x ∂torusVolume 2) = 0 := by
    have hs : PeriodicTest (fun x => cosinePotential (1 : Fin 2) x ^ 2) :=
      ⟨hc.test.1.pow 2,fun b x => by simp only [hc.test.2 b x]⟩
    unfold W
    rw [integral_sub hs.integrable (integrable_const _),cosine_second_moment]
    simp
  have hi : JointPeriodicTest (fun x => mode a x ^ 2) :=
    joint_of_periodic ((mode_test a).1.pow 2) (fun b x => by rw [(mode_test a).2.1 b x])
  have h := hw.pair_mean hm (a.injective.ne (by decide : (1 : Fin 2) ≠ 0))
  change (∫ x, mode a x ^ 2 - 1 / 2 ∂Measure.pi (fun _ => torusVolume 2)) = 0 at h
  rw [integral_sub (joint_integrable hi) (integrable_const _)] at h
  simpa using sub_eq_zero.mp h

theorem initial_mass : ∫ x, initial a x ∂Measure.pi (fun _ => torusVolume 2) = 1 := by
  unfold initial
  rw [integral_add (integrable_const _) ((joint_integrable (mode_test a)).const_mul _),
    integral_const_mul,mode_mean]
  simp

theorem initial_moment :
    ∫ x, initial a x * mode a x ∂Measure.pi (fun _ => torusVolume 2) = 9 / 20 := by
  have hi : JointPeriodicTest (fun x => mode a x ^ 2) :=
    joint_of_periodic ((mode_test a).1.pow 2) (fun b x => by rw [(mode_test a).2.1 b x])
  simp only [initial,add_mul,one_mul,mul_assoc,← sq]
  rw [integral_add (joint_integrable (mode_test a)) ((joint_integrable hi).const_mul _),
    integral_const_mul,mode_mean,mode_second]
  norm_num

theorem initial_entropy :
    let m := Measure.pi (fun _ : Fin N => torusVolume 2)
    absoluteKL m (initial a) ≠ ∞ ∧ logPairing m (initial a) (initial a) ≤ 1 := by
  intro m
  have ht := initial_test a
  have hl : JointPeriodicTest (fun x => initial a x * log (initial a x)) := by
    refine joint_of_periodic (ht.1.mul (ht.1.log fun x => (initial_pos a x).ne')) ?_
    intro b x
    simp only [ht.2.1 b x]
  have hn := ae_of_all m fun x => (initial_pos a x).le
  have hi := joint_integrable hl
  refine ⟨(absoluteKL_formula hn (initial_mass a)).1.mpr hi,?_⟩
  apply le_trans _ (initial_mass a).le
  refine integral_mono hi (joint_integrable ht) fun x => ?_
  have hx : log (initial a x) ≤ 1 := by
    apply (log_le_sub_one_of_pos (initial_pos a x)).trans
    unfold initial
    linarith [(abs_le.mp (mode_abs a x)).2]
  exact mul_le_of_le_one_right (initial_pos a x).le hx

end Checks.Labels

end JabinWang
