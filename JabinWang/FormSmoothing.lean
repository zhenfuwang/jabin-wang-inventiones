import JabinWang.FormAveraging
import JabinWang.FormTruncation

/-!
# Form convergence of smooth approximations on the torus
-/

namespace JabinWang

open MeasureTheory Real Filter Set
open scoped ENNReal Topology ContDiff

variable {d : ℕ} {k g f φ : Cell d → ℝ} {p r A B C ε : ℝ}

theorem smoothSeq_sub_torus (hi : Integrable k (torusVolume d))
    (hp : ∀ b : Fin d → ℤ, Function.Periodic k (fun i => (b i : ℝ)))
    (hj : Integrable g (torusVolume d))
    (hq : ∀ b : Fin d → ℤ, Function.Periodic g (fun i => (b i : ℝ))) (n : ℕ) :
    smoothSeq volume (fun x => k x - g x) n =
      fun x => smoothSeq volume k n x - smoothSeq volume g n x := by
  funext x
  have hs (b : Fin d → ℤ) :
      Function.Periodic (fun x => k x - g x) (fun i => (b i : ℝ)) :=
    fun y => congrArg₂ (· - ·) (hp b y) (hq b y)
  rw [smoothSeq_eq_torus (f := fun y => k y - g y) (hi.sub hj) hs,smoothSeq_eq_torus hi hp,smoothSeq_eq_torus hj hq]
  have hu := (torusMollifier_test d n).shift (-x)
  simp only [sub_mul]
  simp_rw [sub_eq_add_neg _ x]
  exact integral_sub (hu.integrable_mul_right hi) (hu.integrable_mul_right hj)

theorem FormApproximation.bounded_smoothing (hd : 1 < d) (hm : Measurable k)
    (hp : ∀ b : Fin d → ℤ, Function.Periodic k (fun i => (b i : ℝ)))
    (hb : ∀ x, ‖k x‖ ≤ C) : FormApproximation (smoothSeq volume k) k := by
  have hh : Integrable k (torusVolume d) :=
    Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ hb)
  have hl := periodic_locallyIntegrable hp hh
  have hd' : (1:ℝ) < d := by exact_mod_cast hd
  refine FormApproximation.dominated hd hd' (by linarith)
    (fun n => (smoothSeq_smooth hl n).continuous.measurable.sub hm)
    (integrable_const ((C + C) ^ (d:ℝ))) (fun n => ae_of_all _ fun x => ?_)
    (ae_restrict_of_ae (smoothSeq_ae hl))
  exact Real.rpow_le_rpow (norm_nonneg _)
    ((norm_sub_le _ _).trans (add_le_add (smoothSeq_bound hb _ _) (hb x))) (Nat.cast_nonneg _)

theorem FormApproximable.smooth (h : FormApproximable k) (hd : 1 < d)
    (hi : Integrable k (torusVolume d))
    (hp : ∀ b : Fin d → ℤ, Function.Periodic k (fun i => (b i : ℝ))) :
    FormApproximation (smoothSeq volume k) k := by
  intro ε hε
  have hδ : 0 < ε/3 := by positivity
  obtain ⟨g,hm,hq,⟨M,hM⟩,hb⟩ := h _ hδ
  have hj : Integrable g (torusVolume d) :=
    Integrable.of_bound hm.aestronglyMeasurable M (ae_of_all _ hM)
  have hs (b : Fin d → ℤ) :
      Function.Periodic (fun x => k x - g x) (fun i => (b i : ℝ)) :=
    fun y => congrArg₂ (· - ·) (hp b y) (hq b y)
  filter_upwards [FormApproximation.bounded_smoothing hd hm hq hM _ hδ] with n hn
  have hx := ((hb.smooth hs n).add hn).add hb.swap
  rw [smoothSeq_sub_torus hi hp hj hq,show ε/3 + ε/3 + ε/3 = ε by ring] at hx
  simpa only [sub_add_sub_cancel] using hx

end JabinWang
