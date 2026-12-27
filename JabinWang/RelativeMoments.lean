import JabinWang.RelativeSlice
import JabinWang.YoungSquare
import JabinWang.TensorObservation

/-!
# Controlling density and gradient differences by entropy and score moments
-/

namespace JabinWang
open MeasureTheory Filter Real Finset
open Set (Icc Ioc)
open scoped ENNReal Topology

namespace RelativeFlow

variable {d : ℕ} {c b C G τ σ K L : ℝ} {p q f g A B : Cell d → ℝ}
  {P Q V W : Fin d → Cell d → ℝ}

noncomputable def distance (p q : Cell d → ℝ) : ℝ :=
  ∫ x, |p x - q x| ∂torusVolume d

noncomputable def moment (p q : Cell d → ℝ) (P Q : Fin d → Cell d → ℝ)
    (j : Fin d) : ℝ :=
  ∫ x, p x * |gap p q P Q j x| ∂torusVolume d

noncomputable def fisher (p q : Cell d → ℝ) (P Q : Fin d → Cell d → ℝ)
    (j : Fin d) : ℝ :=
  ∫ x, p x * gap p q P Q j x ^ 2 ∂torusVolume d

theorem distance_nonneg (p q : Cell d → ℝ) : 0 ≤ distance p q :=
  integral_nonneg fun _ => abs_nonneg _

namespace State

theorem pinsker (hp : State p P c C) (hq : State q Q b G) :
    distance p q ^ 2 ≤ 2 * (densityKL (torusVolume d) p q).toReal := by
  obtain ⟨φ,hm,hb,he⟩ := l1_sign_test hp.value.measurable hq.value.measurable
    hp.integrable hq.integrable
  have h := densityKL_observation (ae_of_all _ fun x => (hp.pos x).le)
    hp.mass hq.pos hq.value.measurable hq.mass hm hb
  rw [← he] at h
  have hr := ENNReal.toReal_mono (hp.logDensity.finite hq.logDensity) h
  rw [ENNReal.toReal_ofReal (by positivity)] at hr
  simp only [Pi.sub_apply, Real.norm_eq_abs] at hr
  unfold distance
  linarith only [hr]

theorem ratio_ge_one (hp : State p P c C) : 1 ≤ C / c := by
  rw [one_le_div hp.positive]
  exact (hp.lower 0).trans ((le_abs_self _).trans (hp.upper 0))

theorem moment_nonneg (hp : State p P c C) (q : Cell d → ℝ) (Q : Fin d → Cell d → ℝ)
    (j : Fin d) : 0 ≤ moment p q P Q j :=
  integral_nonneg fun x => mul_nonneg (hp.pos x).le (abs_nonneg _)

theorem fisher_integrable (hp : State p P c C) (hq : State q Q b G) (j : Fin d) :
    Integrable (fun x => p x * gap p q P Q j x ^ 2) (torusVolume d) := by
  have h := hp.gap_obs hq j
  simp only [sq]
  exact (h.mul h).weighted hp.integrable

theorem moment_sq (hp : State p P c C) (hq : State q Q b G) (j : Fin d) :
    moment p q P Q j ^ 2 ≤ fisher p q P Q j := by
  have hab (x) := abs_of_pos (hp.pos x)
  have hi : Integrable (fun x => |p x| * |gap p q P Q j x| ^ 2) (torusVolume d) := by
    simp only [hab,sq_abs]
    exact hp.fisher_integrable hq j
  have h := weighted_square hp.integrable hi
  simpa only [moment,fisher,hab,sq_abs,hp.mass,one_mul] using h

theorem gradient_gap (hp : State p P c C) (hq : State q Q b G) (j : Fin d) :
    distance (P j) (Q j) ≤ moment p q P Q j + distance p q * (G / b) := by
  have hi := (hp.gap_obs hq j).norm.weighted hp.integrable
  have hj := ((hp.value.sub hq.value).norm.integrable (torusVolume d)).mul_const (G / b)
  unfold distance moment
  rw [← integral_mul_const, ← integral_add hi hj]
  refine integral_mono (((hp.grad j).sub (hq.grad j)).norm.integrable _) (hi.add hj) ?_
  intro x
  have he : P j x - Q j x = p x * gap p q P Q j x + (p x - q x) * score q Q j x := by
    have h := (hp.pos x).ne'
    have h' := (hq.pos x).ne'
    unfold gap score
    field_simp
    ring
  dsimp only
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (hp.pos x)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hq.score_bound j x) (abs_nonneg _))

end State

end RelativeFlow

end JabinWang
