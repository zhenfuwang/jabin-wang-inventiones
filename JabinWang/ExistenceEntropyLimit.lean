import JabinWang.ExistenceLower
import JabinWang.ExistenceTruncation

/-!
# Lower semicontinuity of time-weighted entropy
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {J : Type*} {l : Filter ι} {u : ι → Trial μ J} {q : State μ J} {a : Ω → ℝ}

theorem entropy_minorants (h : Converges μ l (fun i => (u i).toState) q) (ha : Weight μ a) :
    Minorized μ l (fun i => ∫ x, (u i).H x * a x ∂μ) (fun x => q.H x * a x) := by
  let r := q.logCut
  let f := fun n x => r n x * a x
  let g := fun n x => (1 - Real.exp (r n x)) * a x
  have hf (n) : MemLp (f n) ∞ μ := bounded_product (q.logCut_top n) ha.bounded
  have hg (n) : Integrable (g n) μ := by
    have hi : MemLp (fun x => 1 - Real.exp (r n x)) ∞ μ :=
      (memLp_const 1).sub (q.logCut_exp n)
    exact (bounded_product hi ha.bounded).integrable le_top
  let F := fun n x => q.p x * f n x + g n x
  have hi (v : State μ J) (n) : Integrable (fun x => v.p x * f n x) μ :=
    v.mass.mul_of_top_left (hf n)
  have he (n x) : F n x = (q.p x * r n x + (1 - Real.exp (r n x))) * a x := by
    simp only [F, f, g, add_mul, mul_assoc]
  refine ⟨q.H_measurable.mul ha.measurable, F, fun n => (hi q n).add (hg n), ?_, ?_, ?_⟩
  · intro n
    filter_upwards [ha.nonneg] with x hx
    rw [he]
    exact mul_nonneg (q.logCut_nonneg n x) hx
  · filter_upwards with x
    simp only [he]
    exact (q.logCut_limit x).mul_const (a x)
  intro n
  unfold F
  rw [integral_add (hi q n) (hg n)]
  refine Lower.of_minorant ((h.density (f n) (hf n)).add_const (∫ x, g n x ∂μ)) ?_
  intro i
  rw [← integral_add (hi (u i).toState n) (hg n)]
  refine integral_mono_ae ((hi (u i).toState n).add (hg n))
    ((u i).entropy.mul_of_top_left ha.bounded) ?_
  filter_upwards [ha.nonneg] with x hx
  change (u i).p x * (r n x * a x) + (1 - Real.exp (r n x)) * a x ≤ _
  rw [← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right (entropy_support ((u i).nonneg x) (r n x)) hx

end JabinWang.Existence
