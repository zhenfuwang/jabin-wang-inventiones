import JabinWang.InviscidIntegralLimit
import JabinWang.InviscidCurrent

/-!
# Continuity of the drift and square terms

For a possibly unbounded external field the majorant uses the current
of the actual particle solution on a time prefix. No squared field
or uniform bound on the velocity occurs in the argument.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set Filter Finset FirstOrder
open scoped Topology RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {e : Fin d → E} {F : Cell d → E}
  {s t C : ℝ} {g : ℝ → Fin d → Cell d → ℝ} {u : ℕ → ℝ → Fin d → Cell d → ℝ}

noncomputable def driftTest (e : Fin d → E) (F : Cell d → E) (α : ℝ)
    (g : ℝ → Fin d → Cell d → ℝ) (z : ℝ × Cell d) :=
  ⟪F z.2, gradientVector e g z⟫ - α * testPower e g z

theorem RegularGradient.drift_bound (h : RegularGradient g C t) (he : Orthonormal ℝ e)
    (F : Cell d → E) (α : ℝ) {z : ℝ × Cell d} (hz : z.1 ∈ Icc 0 t) :
    ‖driftTest e F α g z‖ ≤ ‖F z.2‖ * (d * C) + |α| * (d * C) ^ 2 := by
  have hb := h.norm he hz
  refine (norm_sub_le _ _).trans (add_le_add
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))) ?_)
  rw [norm_mul, Real.norm_eq_abs, testPower, norm_pow, norm_norm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) (abs_nonneg _)

theorem GradientLimit.drift (h : GradientLimit u g C t) (he : Orthonormal ℝ e)
    (α : ℝ) (hp : ProbabilityData ρ t) (hs : s ∈ Icc 0 t)
    (hF : ∀ i, Integrable (fun z => F (z.2 i)) (particleLaw (jointVolume N d) ρ s)) :
    IntegralLimit (particleLaw (jointVolume N d) ρ s)
      (fun n => movingSum N (driftTest e F α (u n))) (movingSum N (driftTest e F α g)) := by
  letI := hp.spacetime_finite hs.2
  refine IntegralLimit.moving (U := fun n => driftTest e F α (u n)) fun i => ?_
  have hm (n) := (gradient_measurable e (h.seq n).measurable).comp_measurable
    (timePosition_measurable (d := d) i)
  refine IntegralLimit.dominated (fun n =>
    ((hF i).aestronglyMeasurable.inner (hm n).aestronglyMeasurable).sub
      (aestronglyMeasurable_const.mul
        ((hm n).norm.measurable.pow_const 2).aestronglyMeasurable))
    (((hF i).norm.mul_const (d * C)).add (integrable_const (|α| * (d * C) ^ 2))) ?_ ?_
  · intro n
    filter_upwards [prefix_time ρ hs.2] with z hz
    exact (h.seq n).drift_bound he F α (z := timePosition i z) hz
  · filter_upwards [particleLaw_ae_cell ρ hs h.tendsto] with z hz
    have ht := gradient_tendsto (u := u) (g := g) e (z := timePosition i z) (hz i)
    exact (tendsto_const_nhds.inner ht).sub ((ht.norm.pow 2).const_mul α)

end JabinWang.Inviscid
