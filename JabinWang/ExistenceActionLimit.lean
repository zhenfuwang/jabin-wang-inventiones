import JabinWang.ExistenceLower
import JabinWang.ExistenceTruncation

/-!
# Lower semicontinuity of time-weighted Fisher information
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {J : Type*} {l : Filter ι} {u : ι → Trial μ J} {q : State μ J} {a : Ω → ℝ}

theorem action_minorants (h : Converges μ l (fun i => (u i).toState) q)
    (ha : Weight μ a) (j : J) :
    Minorized μ l (fun i => ∫ x, (u i).I j x * a x ∂μ) (fun x => q.I j x * a x) := by
  let r := q.scoreCut j
  let f := fun n x => 2 * r n x * a x
  let g := fun n x => r n x ^ 2 * a x
  have hf (n) : MemLp (f n) ∞ μ :=
    bounded_product ((q.scoreCut_top j n).const_mul 2) ha.bounded
  have hg (n) : MemLp (g n) ∞ μ := by
    simp only [g, pow_two]
    exact bounded_product (bounded_product (q.scoreCut_top j n) (q.scoreCut_top j n)) ha.bounded
  let F := fun n x => q.w j x * f n x - q.p x * g n x
  have hi (v : State μ J) (n) : Integrable (fun x => v.w j x * f n x) μ :=
    (v.current j).mul_of_top_left (hf n)
  have hi' (v : State μ J) (n) : Integrable (fun x => v.p x * g n x) μ :=
    v.mass.mul_of_top_left (hg n)
  have he (n x) : F n x = (q.w j x * (2 * r n x) - q.p x * r n x ^ 2) * a x := by
    simp only [F, f, g, sub_mul, mul_assoc]
  refine ⟨(q.I_measurable j).mul ha.measurable, F, fun n => (hi q n).sub (hi' q n), ?_, ?_, ?_⟩
  · intro n
    filter_upwards [ha.nonneg] with x hx
    rw [he]
    exact mul_nonneg (q.scoreCut_nonneg j n x) hx
  · filter_upwards with x
    simp only [he]
    exact (q.scoreCut_limit j x).mul_const (a x)
  intro n
  unfold F
  rw [integral_sub (hi q n) (hi' q n)]
  refine Lower.of_minorant ((h.field j (f n) (hf n)).sub (h.density (g n) (hg n))) ?_
  intro i
  rw [← integral_sub (hi (u i).toState n) (hi' (u i).toState n)]
  refine integral_mono_ae ((hi (u i).toState n).sub (hi' (u i).toState n))
    (((u i).action j).mul_of_top_left ha.bounded) ?_
  filter_upwards [ha.nonneg] with x hx
  change (u i).w j x * (2 * r n x * a x) - (u i).p x * (r n x ^ 2 * a x) ≤ _
  rw [← mul_assoc, ← mul_assoc ((u i).p x), ← sub_mul]
  exact mul_le_mul_of_nonneg_right (action_support ((u i).positive x) _ _) hx

end JabinWang.Existence
