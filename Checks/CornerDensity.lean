import JabinWang.Theorem2Bounded
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# A Lipschitz reference with a corner

Distance to the origin in one circle coordinate is locally the absolute
value. Subtracting its spatial mean and adding one gives a probability
density that fails to be differentiable at the origin.
-/

namespace JabinWang.Checks.Corner
open MeasureTheory Set Filter Topology Inviscid

noncomputable def height (x : Cell 2) := ‖(x 0 : AddCircle (1 : ℝ))‖

theorem height_bound (x : Cell 2) : height x ≤ 1 / 2 := by
  simpa only [height, abs_one] using
    AddCircle.norm_le_half_period 1 (x := (x 0 : AddCircle (1 : ℝ))) one_ne_zero

theorem height_lipschitz : LipschitzWith 1 height := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  refine (abs_norm_sub_norm_le _ _).trans (le_trans ?_ (norm_le_pi_norm (x - y) 0))
  rw [← AddCircle.coe_sub]
  exact QuotientAddGroup.norm_mk_le_norm

theorem height_integrable : Integrable height (torusVolume 2) := by
  refine (integrable_const (1 / 2 : ℝ)).mono' height_lipschitz.continuous.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  simpa only [height, Real.norm_eq_abs, abs_norm] using height_bound x

noncomputable def base := 1 - ∫ x, height x ∂torusVolume 2
noncomputable def profile (x : Cell 2) := base + height x

theorem bounds (x : Cell 2) : 1 / 2 ≤ profile x ∧ ‖profile x‖ ≤ 3 / 2 := by
  have hm := integral_mono height_integrable (integrable_const (1 / 2 : ℝ)) height_bound
  simp only [integral_const, measureReal_univ_eq_one, one_smul] at hm
  have hn : 0 ≤ ∫ x, height x ∂torusVolume 2 := integral_nonneg (fun _ => norm_nonneg _)
  have hp : 0 ≤ height x := norm_nonneg _
  unfold profile base
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  constructor <;> linarith [height_bound x]

theorem mass : (∫ x, profile x ∂torusVolume 2) = 1 := by
  unfold profile
  rw [integral_add (integrable_const _) height_integrable, integral_const, measureReal_univ_eq_one,
    one_smul, base, sub_add_cancel]

theorem periodic (b : Fin 2 → ℤ) : Function.Periodic profile (fun j => (b j : ℝ)) := by
  have hz : ((b 0 : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    (AddCircle.coe_eq_zero_iff _).mpr ⟨b 0, by simp⟩
  intro x
  simp only [profile, height, Pi.add_apply, AddCircle.coe_add, hz, add_zero]

theorem lipschitz : LipschitzWith 1 profile := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [profile, dist_add_left] using height_lipschitz.dist_le_mul x y

theorem corner : ¬ DifferentiableAt ℝ profile 0 := by
  intro hd
  let u : ℝ → Cell 2 := fun a _ => a
  have hu : DifferentiableAt ℝ u 0 := differentiableAt_pi.mpr fun _ => differentiableAt_id
  have hp : DifferentiableAt ℝ (fun a => profile (u a) - base) 0 :=
    (hd.comp (0 : ℝ) hu).sub_const _
  apply not_differentiableAt_abs_zero
  apply hp.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (show -(1 / 2 : ℝ) < 0 by norm_num)
    (show (0 : ℝ) < 1 / 2 by norm_num)] with a ha
  have hv : |a| ≤ |(1 : ℝ)| / 2 := by rw [abs_one]; exact (abs_lt.mpr ha).le
  simp only [profile, height, u, (AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr hv,
    add_sub_cancel_left]

theorem sobolev (t : ℝ) : W1Reference (fun _ => profile) t (1/2) (3/2) 1 := by
  have hs : SelectedDensity (fun _ => profile) (fun z => profile z.2) t (1/2) (3/2) 1 :=
    ⟨lipschitz.continuous.comp continuous_snd, fun _ => periodic, fun z => (bounds z.2).1,
      fun z => (bounds z.2).2, fun _ => mass, fun _ => lipschitz.dist_le_mul,
      ae_eq_refl _, ae_of_all _ fun _ => ae_eq_refl _⟩
  have hr := (hs.regular zero_le_one).slices 0
  refine ⟨hs.continuous.measurable, periodic, mass,
    ae_of_all _ fun _ => ae_of_all _ fun x => (bounds x).1, ae_of_all _ fun _ =>
      ⟨ae_of_all _ fun x => ?_, _, hr.toTorusW11, fun j => ae_of_all _ (hr.bound j)⟩,
    by norm_num, zero_le_one⟩
  exact (Real.norm_eq_abs _).symm.le.trans (bounds x).2

end JabinWang.Checks.Corner
