import JabinWang.InviscidRateLimit
import JabinWang.PeriodicSmoothing

/-!
# Mollification of a bounded weak test in space and time

At a fixed averaging scale, all first derivatives are bounded on
the ambient space. Only the spatial bound must be independent of
the averaging scale in the subsequent limit.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set Filter Finset
open scoped Topology

variable {N d : ℕ} {ρ : ℝ → (Fin N → Cell d) → ℝ} {p a : ℝ × Cell d → ℝ}
  {g : ℝ → Fin d → Cell d → ℝ} {t s C : ℝ}

theorem cellSlab_ac (d : ℕ) (t : ℝ) : cellSlab d t ≪ cellTimeVolume d :=
  Measure.absolutelyContinuous_restrict.prod
    (show torusVolume d ≪ volume from Measure.absolutelyContinuous_restrict)

theorem bounded_local (hm : Measurable a) (hb : ∀ z, ‖a z‖ ≤ C) :
    LocallyIntegrable a (cellTimeVolume d) :=
  (locallyIntegrable_const C).mono hm.aestronglyMeasurable
    (ae_of_all _ fun z => (hb z).trans (le_abs_self _))

structure LipschitzTest (p a : ℝ × Cell d → ℝ) (g : ℝ → Fin d → Cell d → ℝ) (C : ℝ) :
    Prop where
  continuous : Continuous p
  periodic : SpacePeriodic p
  bounded : ∃ B, ∀ z, ‖p z‖ ≤ B
  time : WeakPartial (cellTimeVolume d) p a (1, 0)
  time_measurable : Measurable a
  time_bound : ∃ R, ∀ z, ‖a z‖ ≤ R
  space : ∀ j, WeakPartial (cellTimeVolume d) p (fun z => g z.1 j z.2) (spaceAxis j)
  measurable : ∀ j, Measurable (fun z : ℝ × Cell d => g z.1 j z.2)
  bound : ∀ j q x, |g q j x| ≤ C

noncomputable abbrev mollifiedTest (p : ℝ × Cell d → ℝ) :=
  smoothSeq (cellTimeVolume d) p

namespace LipschitzTest

theorem smooth (h : LipschitzTest p a g C) (n : ℕ) : Test (mollifiedTest p n) :=
  ⟨smoothSeq_smooth h.continuous.locallyIntegrable n, fun b => smoothSeq_periodic (h.periodic b) n⟩

theorem values (h : LipschitzTest p a g C) (t : ℝ) :
    ∃ B, ValueLimit (fun n => Function.curry (mollifiedTest p n)) (Function.curry p) B t := by
  obtain ⟨B, hb⟩ := h.bounded
  exact ⟨B, fun n q => ((h.smooth n).slice q).1.continuous.measurable,
    fun n q _ x => smoothSeq_bound hb n (q, x),
    fun q _ x => ContDiffBump.convolution_tendsto_right_of_continuous
      (μ := cellTimeVolume d) (φ := smallBump _) (smallBump_tendsto _) h.continuous (q, x)⟩

theorem grad_eq (h : LipschitzTest p a g C) (n : ℕ) (j : Fin d) (z : ℝ × Cell d) :
    testGradient (mollifiedTest p n) z.1 j z.2 =
      smoothSeq (cellTimeVolume d) (fun y => g y.1 j y.2) n z :=
  (h.space j).smoothSeq h.continuous.locallyIntegrable n z

theorem gradients (h : LipschitzTest p a g C) (t : ℝ) :
    GradientLimit (fun n => testGradient (mollifiedTest p n)) g C t := by
  refine ⟨fun n => ⟨fun j => ((h.smooth n).derivative j).smooth.continuous.measurable, ?_⟩,
    ⟨h.measurable, fun q _ j x => h.bound j q x⟩, ?_⟩
  · intro q _ j x
    exact (congrArg abs (h.grad_eq n j (q, x))).trans_le
      (smoothSeq_bound (f := fun y : ℝ × Cell d => g y.1 j y.2)
        (fun y => h.bound j y.1 y.2) n (q, x))
  · apply (cellSlab_ac d t).ae_le
    apply ae_all_iff.mpr
    intro j
    filter_upwards [smoothSeq_ae (bounded_local (h.measurable j)
      (fun z => h.bound j z.1 z.2))] with z hz
    exact hz.congr' (Eventually.of_forall fun n => (h.grad_eq n j z).symm)

theorem time_limit (h : LipschitzTest p a g C) (hp : ProbabilityData ρ t) (hs : s ∈ Icc 0 t)
    (i : Fin N) : IntegralLimit (particleLaw (jointVolume N d) ρ s)
      (fun n => timeDerivative (mollifiedTest p n) ∘ timePosition i) (a ∘ timePosition i) := by
  letI := hp.spacetime_finite hs.2
  have he (n) : timeDerivative (mollifiedTest p n) = mollifiedTest a n :=
    funext (h.time.smoothSeq h.continuous.locallyIntegrable n)
  obtain ⟨R, hr⟩ := h.time_bound
  have hi := bounded_local h.time_measurable hr
  simp only [he]
  refine IntegralLimit.dominated (fun n => (((smoothSeq_smooth hi n).continuous.measurable).comp
    (timePosition_measurable i)).aestronglyMeasurable)
    (integrable_const R) (fun n => ae_of_all _ fun z => smoothSeq_bound hr n _) ?_
  exact (particleLaw_ae_cell ρ hs ((cellSlab_ac d t).ae_le (smoothSeq_ae hi))).mono
    fun _ hz => hz i

end LipschitzTest
end JabinWang.Inviscid
