import JabinWang.VortexDivergence
import JabinWang.SkewPotential
import JabinWang.DyadicGradient
import JabinWang.TorusClip
import JabinWang.LipschitzPartial

/-!
# Essential unboundedness of the stream function

The logarithmic stream is integrable but exceeds every fixed absolute
bound on a box of positive volume. Adding a function with bounded weak
partials cannot remove this obstruction.
-/

namespace JabinWang
open MeasureTheory Set Real Filter
open scoped ENNReal

theorem TorusPartial.memLp_top {d : ℕ} {u : Cell d → ℝ} {g : Fin d → Cell d → ℝ}
    {C : ℝ} (hC : 0 ≤ C)
    (hp : ∀ b : Fin d → ℤ, Function.Periodic u (fun j => (b j : ℝ)))
    (hi : Integrable u (torusVolume d)) (hw : ∀ j, TorusPartial u (g j) j)
    (hg : ∀ j, ∀ b : Fin d → ℤ, Function.Periodic (g j) (fun l => (b l : ℝ)))
    (hj : ∀ j, Integrable (g j) (torusVolume d))
    (hb : ∀ j x, |g j x| ≤ C) : MemLp u ∞ (torusVolume d) := by
  obtain ⟨v, hv, hl⟩ := exists_lipschitz_of_weak_bound hC (periodic_locallyIntegrable hp hi)
    (fun j => (hw j).weak_L1 hp hi (hg j) (hj j))
    (fun j => ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb j x)
  apply MemLp.of_bound hi.aestronglyMeasurable (d * C + ‖v 0‖)
  filter_upwards [ae_cell_norm_le d, ae_restrict_of_ae hv] with x hx he
  rw [← he]
  have h := hl x 0
  rw [dist_zero_right] at h
  exact (norm_le_norm_sub_add (v x) (v 0)).trans (add_le_add_right
    ((dist_eq_norm _ _).ge.trans (h.trans (mul_le_of_le_one_right (by positivity) hx))) _)

namespace Vortex

theorem stream_large (B : ℝ) :
    0 < torusVolume 2 {x | ¬ |stream x| ≤ B} := by
  let r := min (1 / 4 : ℝ) (exp (-(2 * B)))
  have hr : 0 < r := lt_min (by norm_num) (exp_pos _)
  have hr₁ : r ≤ 1 / 4 := min_le_left _ _
  have hr₂ : r ≤ exp (-(2 * B)) := min_le_right _ _
  let S := univ.pi fun _ : Fin 2 => Ico (r / 2) r
  have hm : MeasurableSet S := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hb : S ⊆ univ.pi (fun _ => Ico (0 : ℝ) 1) :=
    fun _ hx i hi => Ico_subset_Ico (by positivity) (by linarith) (hx i hi)
  have hs : 0 < torusVolume 2 S := by
    rw [torusVolume, Measure.restrict_apply hm, inter_eq_self_of_subset_left hb,
      show S = univ.pi (fun _ : Fin 2 => Ico (r / 2) r) from rfl, Real.volume_pi_Ico,
      Fin.prod_univ_two]
    have hdiff : 0 < r - r / 2 := by linarith
    positivity
  refine hs.trans_le (measure_mono ?_)
  intro x hx
  have h (j : Fin 2) := hx j (mem_univ _)
  have hl (j : Fin 2) : 0 < x j := lt_of_lt_of_le (by positivity) (h j).1
  have hu (j : Fin 2) : x j < 1 / 4 := (h j).2.trans_le hr₁
  have hd : displacement x = x := displacement_eq fun i =>
    ⟨by linarith [hl i], by linarith [hu i]⟩
  have ha (j : Fin 2) : x j ^ 2 < r / 2 := by
    nlinarith [mul_lt_mul_of_pos_left (hu j) (hl j), (h j).2]
  have hp : 0 < squareRadius x := by
    have := hl 0
    unfold squareRadius
    positivity
  have hlog : log (squareRadius x) < -(2 * B) :=
    (log_lt_iff_lt_exp hp).mpr (lt_of_lt_of_le (by
      unfold squareRadius
      linarith [ha 0, ha 1]) hr₂)
  change ¬ |stream x| ≤ B
  rw [stream, hd]
  linarith [neg_le_abs (log (squareRadius x) / 2)]

theorem stream_not_memLp_top : ¬ MemLp stream ∞ (torusVolume 2) := by
  intro h
  exact (stream_large _).ne' (ae_iff.mp (cell_linf_bound h))

end Vortex
end JabinWang
