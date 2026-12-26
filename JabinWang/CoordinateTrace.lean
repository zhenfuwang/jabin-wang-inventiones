import JabinWang.MeanDuality

/-!
# From coordinate scores to the weak Laplacian identity

The derivative of a smooth periodic test is another such test. Pairing
the score with each first derivative and summing gives the trace of the
particle Hessian. Compactness of the time slab and periodicity ensure
integrability of the coordinate pairings.
-/

namespace JabinWang
open MeasureTheory Set
open scoped RealInnerProductSpace ContDiff

variable {d N : ℕ} {f : ℝ × Cell d → ℝ}

theorem SpacePeriodic.partial (h : SpacePeriodic f) (j : Fin d) :
    SpacePeriodic (spacePartial j f) := by
  intro b z
  unfold spacePartial
  rw [← fderiv_comp_add_right,
    show (fun w => f (w + (0, fun i => (b i : ℝ)))) = f from funext (h b)]

/-- A continuous periodic test is uniformly bounded on each finite time slab. -/
theorem SpacePeriodic.boundedOn (h : SpacePeriodic f) (hc : Continuous f) (t : ℝ) :
    ∃ C : ℝ, ∀ z, z.1 ∈ Icc 0 t → ‖f z‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := t)).prod
    (isCompact_Icc (a := (0 : Cell d)) (b := 1))).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C, fun z hz => ?_⟩
  let y : Cell d := fun j => Int.fract (z.2 j)
  have hy : y ∈ Icc (0 : Cell d) 1 :=
    ⟨fun _ => Int.fract_nonneg _, fun _ => (Int.fract_lt_one _).le⟩
  have he : (z.1, y) + (0, fun j => (⌊z.2 j⌋ : ℝ)) = z := by
    ext j
    · simp
    · simp only [Prod.snd_add, y, Pi.add_apply, Int.fract, sub_add_cancel]
  have hper := h (fun j => ⌊z.2 j⌋) (z.1, y)
  rw [he] at hper
  rw [hper]
  exact hC (z.1, y) ⟨hz, hy⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ : Measure (ℝ × (Fin N → Cell d))} {u : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {t : ℝ}

/-- Coordinate score testing implies the weak gradient identity in
Definition 2 on the class of sums of smooth periodic tests. -/
theorem CoordinateScore.gradient [IsFiniteMeasure μ] (h : CoordinateScore μ u e)
    (hu : ∀ i, MemLp (u i) 2 μ) (he : Orthonormal ℝ e)
    (ht : ∀ᵐ z ∂μ, z.1 ∈ Icc 0 t) :
    WeakGradientTesting μ u (torusTests N e) := by
  rintro φ ⟨f, hd, hp, rfl⟩
  have hd' (j : Fin d) : ContDiff ℝ ∞ (spacePartial j f) :=
    (hd.fderiv_right (by simp)).clm_apply contDiff_const
  rw [testTrace, scoreCross, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hm : Measurable (timePosition (X := Cell d) i) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  have hi (j : Fin d) (_ : j ∈ Finset.univ) :
      Integrable (fun z => spacePartial j f (timePosition i z) * ⟪u i z, e j⟫) μ := by
    obtain ⟨C, hC⟩ := (hp.partial j).boundedOn (hd' j).continuous t
    have hs : Integrable (fun z => ⟪u i z, e j⟫) μ :=
      ((hu i).integrable (by norm_num)).inner_const _
    exact hs.bdd_mul' ((hd' j).continuous.measurable.comp hm).aestronglyMeasurable
      (ht.mono fun z hz => hC (timePosition i z) hz)
  simp only [torusTests_hessian he]
  simp only [ParticleTest.lift, classicalTest, Equiv.symm_apply_apply,
    Function.comp_apply, inner_sum, real_inner_smul_right]
  rw [integral_finset_sum Finset.univ hi, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa only [mul_comm] using h i j (spacePartial j f) (hd' j) (hp.partial j)

end JabinWang
