import JabinWang.TorusLogTest
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Checks for periodic approximation of logarithmic tests
-/

namespace JabinWang.Checks
open MeasureTheory Set

variable {d N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def flatFields (d : ℕ) : ℝ → InteractionFields (Cell d) d :=
  fun _ => ⟨0, 0, 0, 0⟩

private def flatEquation (d : ℕ) (E : Type*) [Zero E] : ReferenceEquation (Cell d) E :=
  ⟨0, 0, 0, 0, 0⟩

/-- A unit reference density works for every particle flow of mass one.
The joint density need not be stationary or symmetric. -/
example {ρ : ℝ → (Fin N → Cell d) → ℝ} {e : Fin d → E} {s t : ℝ}
    (he : Orthonormal ℝ e) (hs : s ∈ Icc 0 t)
    (hm : Measurable (Function.uncurry ρ)) (hp : ∀ q x, 0 ≤ ρ q x)
    (hmass : ∀ q ∈ Icc 0 t, (∫ x, ρ q x ∂(Measure.pi fun _ => torusVolume d)) = 1) :
    LogTestClosure (torusVolume d) ρ (fun _ _ => 1) (flatFields d) e (flatEquation d E)
      (torusTests N e) s := by
  haveI := particleLaw_finite hm hp hmass
  have hz : TorusLogRegularity ρ (fun _ _ => 1) (flatFields d) e (flatEquation d E) t := by
    constructor
    · have hgrad : logComponent (fun _ _ => 1) (flatFields d) = (fun _ _ => 0) := by
        funext j z
        simp [logComponent, flatFields]
      simp [ParticleTest.logData, hgrad, flatEquation, flatFields]
      constructor
      · exact continuous_const
      · exact fun _ _ => rfl
      · exact continuous_const.locallyIntegrable
      · exact fun _ => continuous_const.locallyIntegrable
      · exact fun _ => continuous_const.locallyIntegrable
      all_goals simp [WeakPartial]
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp [logComponent, flatFields]⟩
    · intro i
      constructor
      · exact SmoothingEnvelope.of_bound (C := 0) (by simp [ParticleTest.logData, flatEquation])
      · exact fun _ => SmoothingEnvelope.of_bound (C := 0) (by simp [ParticleTest.logData, flatFields])
  exact hz.closure he hs hm hp hmass (fun _ _ _ => zero_lt_one)

/-- A moving cosine mode keeps its spatial period after mollification.
Traces converge even under a measure concentrated at a single position. -/
example (j : Fin d) (q : ℝ) (ν : Measure (Cell d)) [IsFiniteMeasure ν] :
    let f := fun z : ℝ × Cell d => Real.cos ((z.2 j + z.1) * (2 * Real.pi))
    (∀ n, SpacePeriodic (smoothSeq (cellTimeVolume d) f n)) ∧
      LpApproximation ν 1 (fun n x => smoothSeq (cellTimeVolume d) f n (q, x))
        (fun x => f (q, x)) := by
  intro f
  have h : SpacePeriodic f := by
    intro a z
    simp only [f, Prod.snd_add, Prod.fst_add, Pi.add_apply, add_zero]
    rw [add_right_comm, add_mul, Real.cos_add_int_mul_two_pi]
  refine ⟨fun n a => smoothSeq_periodic (h a) n, ?_⟩
  exact smoothSeq_trace (μ := cellTimeVolume d) (ι := fun x => (q, x)) (f := f)
    (continuous_const.prodMk continuous_id) (by unfold f; fun_prop)
    (C := 1) (fun _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)

end JabinWang.Checks
