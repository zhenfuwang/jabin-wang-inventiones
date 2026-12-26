import JabinWang.RegularizedKernel
import JabinWang.SobolevAverage

/-!
# Symmetry of periodic regularization in L¹

Unfold the reflected bump as a single translated periodic test. Its even
symmetry and boundedness at fixed scale allow Fubini with two L¹ factors,
without a uniform bound as the scale tends to zero.
-/

namespace JabinWang
open MeasureTheory ContinuousLinearMap
open scoped ContDiff

variable {d : ℕ} {f g : Cell d → ℝ}

noncomputable def torusMollifier (d n : ℕ) : Cell d → ℝ :=
  periodized ((smallBump (Cell d) n).normed volume)

theorem torusMollifier_test (d n : ℕ) : PeriodicTest (torusMollifier d n) :=
  periodized_smooth (smallBump (Cell d) n).contDiff_normed
    (smallBump (Cell d) n).hasCompactSupport_normed

theorem torusMollifier_neg (n : ℕ) (x : Cell d) :
    torusMollifier d n (-x) = torusMollifier d n x := by
  let B := (smallBump (Cell d) n).normed volume
  let v := fun b : Fin d → ℤ => fun j => (b j : ℝ)
  change (∑' b, B (-x + v b)) = ∑' b, B (x + v b)
  refine Eq.trans ?_ ((Equiv.neg _).tsum_eq (fun b => B (x + v b)))
  refine tsum_congr fun b => ?_
  have hv : v ((Equiv.neg _) b) = -v b := by ext; simp [v]
  rw [hv, show -x + v b = -(x + -v b) by abel]
  exact (smallBump (Cell d) n).normed_neg _

theorem reflected_periodized (n : ℕ) (x y : Cell d) :
    periodized (fun z => (smallBump (Cell d) n).normed volume (x - z)) y =
      torusMollifier d n (y - x) := by
  refine tsum_congr fun b => ?_
  let v : Cell d := fun j => (b j : ℝ)
  let B := (smallBump (Cell d) n).normed volume
  change B (x - (y + v)) = B (y - x + v)
  rw [show x - (y + v) = -(y - x + v) by abel]
  exact (smallBump (Cell d) n).normed_neg _

theorem smoothSeq_eq_torus (hf : Integrable f (torusVolume d))
    (hp : ∀ b : Fin d → ℤ, Function.Periodic f (fun j => (b j : ℝ)))
    (n : ℕ) (x : Cell d) :
    smoothSeq volume f n x = ∫ y, f y * torusMollifier d n (y - x) ∂torusVolume d := by
  let B := (smallBump (Cell d) n).normed volume
  have hd : ContDiff ℝ ∞ (fun y => B (x - y)) :=
    (smallBump (Cell d) n).contDiff_normed.comp (contDiff_const.sub contDiff_id)
  have hc : HasCompactSupport (fun y => B (x - y)) :=
    ((smallBump (Cell d) n).hasCompactSupport_normed (μ := volume)).comp_homeomorph
      (Homeomorph.subLeft x)
  simp_rw [← reflected_periodized]
  rw [← periodized_pairing hd hc f hp hf, smoothSeq, mollify, convolution_eq_swap]
  simp only [B, lsmul_apply, smul_eq_mul, mul_comm]

/-- At fixed scale the regularization can be applied to either L¹ factor. -/
theorem smoothSeq_torus_swap (hf : Integrable f (torusVolume d))
    (hp : ∀ b : Fin d → ℤ, Function.Periodic f (fun j => (b j : ℝ)))
    (hg : Integrable g (torusVolume d))
    (hq : ∀ b : Fin d → ℤ, Function.Periodic g (fun j => (b j : ℝ))) (n : ℕ) :
    (∫ x, f x * smoothSeq volume g n x ∂torusVolume d) =
      ∫ x, g x * smoothSeq volume f n x ∂torusVolume d := by
  obtain ⟨B, hB⟩ := (torusMollifier_test d n).bounded
  have hi : Integrable (fun z : Cell d × Cell d =>
      f z.1 * (g z.2 * torusMollifier d n (z.2 - z.1))) ((torusVolume d).prod (torusVolume d)) := by
    have hj := (hf.mul_prod hg).bdd_mul ((torusMollifier_test d n).1.continuous.measurable.comp
      (measurable_snd.sub measurable_fst)).aestronglyMeasurable ⟨B, fun _ => hB _⟩
    exact hj.congr (ae_of_all _ fun z => by dsimp only [Function.comp_apply]; ring)
  simp_rw [smoothSeq_eq_torus hf hp, smoothSeq_eq_torus hg hq, ← integral_const_mul]
  refine (integral_integral_swap hi).trans (integral_congr_ae (ae_of_all _ fun y =>
    integral_congr_ae (ae_of_all _ fun x => ?_)))
  dsimp only
  rw [← torusMollifier_neg n (y - x), neg_sub, mul_left_comm]

/-- Regularization of a function-valued distribution is ordinary
mollification, even for an unbounded integrable kernel. -/
theorem regularizedAction_of_integrable {ι : Type*} {κ : CellAction d ι} {a : ι}
    (hκ : ∀ φ, PeriodicTest φ → κ a φ = ∫ x, f x * φ x ∂torusVolume d)
    (hf : Integrable f (torusVolume d))
    (hp : ∀ b : Fin d → ℤ, Function.Periodic f (fun j => (b j : ℝ))) (n : ℕ) :
    regularizedAction κ a n = smoothSeq volume f n := by
  funext x
  have ht : PeriodicTest (fun y => torusMollifier d n (y - x)) :=
    ⟨(torusMollifier_test d n).1.comp (contDiff_id.sub contDiff_const),
      fun b y => by dsimp only; rw [add_sub_right_comm]; exact (torusMollifier_test d n).2 b _⟩
  rw [regularizedAction, funext (reflected_periodized n x), hκ _ ht, smoothSeq_eq_torus hf hp]

end JabinWang
