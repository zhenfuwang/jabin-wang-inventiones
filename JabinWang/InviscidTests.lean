import JabinWang.InviscidScore
import JabinWang.InviscidTime
import JabinWang.MovingSlices

/-!
# Periodic additive tests and the variational Fisher inequality

The trace of the weak gradient identity exchanges the Laplacian for
the score pairing. Completion of the square gives a bound for every
real multiple of the test, including the tilt used in (43).
-/

namespace JabinWang.Inviscid
open MeasureTheory Set Finset
open scoped ENNReal ContDiff RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ : Measure (ℝ × (Fin N → Cell d))} {e : Fin d → E} {φ : ℝ × Cell d → ℝ}
  {t : ℝ} {u : Fin N → ℝ × (Fin N → Cell d) → E}

structure Test (φ : ℝ × Cell d → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  periodic : SpacePeriodic φ

noncomputable def testGradient (φ : ℝ × Cell d → ℝ) (s : ℝ) (j : Fin d) (x : Cell d) :=
  spacePartial j φ (s, x)

noncomputable def testLap (φ : ℝ × Cell d → ℝ) (z : ℝ × Cell d) :=
  ∑ j, spacePartial j (spacePartial j φ) z

noncomputable def gradientVector (e : Fin d → E) (g : ℝ → Fin d → Cell d → ℝ)
    (z : ℝ × Cell d) := ∑ j, g z.1 j z.2 • e j

noncomputable def testPower (e : Fin d → E) (g : ℝ → Fin d → Cell d → ℝ)
    (z : ℝ × Cell d) : ℝ := ‖gradientVector e g z‖ ^ 2

namespace Test

theorem derivative (h : Test φ) (j) : Test (spacePartial j φ) :=
  ⟨smooth_partial h.smooth j, h.periodic.partial j⟩

theorem top (h : Test φ) (ht : ∀ᵐ z ∂μ, z.1 ∈ Icc 0 t) (i : Fin N) :
    MemLp (φ ∘ timePosition i) ∞ μ := by
  have hm : Measurable (timePosition (X := Cell d) i) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  obtain ⟨C, hC⟩ := h.periodic.boundedOn h.smooth.continuous t
  exact memLp_top_of_bound (h.smooth.continuous.measurable.comp hm).aestronglyMeasurable
    C (ht.mono fun z hz => hC (timePosition i z) hz)

theorem vector_top (h : Test φ) (ht : ∀ᵐ z ∂μ, z.1 ∈ Icc 0 t)
    (e : Fin d → E) (i : Fin N) :
    MemLp (((classicalTest e φ).lift N).grad i) ∞ μ :=
  sum_memLp_top (e := e) (fun j => (h.derivative j).top ht i)

variable [IsFiniteMeasure μ]

theorem lap (h : Test φ) (ht : ∀ᵐ z ∂μ, z.1 ∈ Icc 0 t) (he : Orthonormal ℝ e) :
    Integrable (movingSum N (testLap φ)) μ ∧
    (∫ z, movingSum N (testLap φ) z ∂μ) =
      testTrace μ ((torusTests N e).hessian ((classicalTest e φ).lift N)) := by
  have hi (i : Fin N) (j : Fin d) (_ : j ∈ Finset.univ) :
      Integrable (fun z => spacePartial j (spacePartial j φ) (z.1, z.2 i)) μ :=
    (((h.derivative j).derivative j).top ht i).integrable le_top
  have hs (i : Fin N) (_ : i ∈ Finset.univ) := integrable_finset_sum Finset.univ (hi i)
  refine ⟨integrable_finset_sum _ hs, ?_⟩
  unfold movingSum testLap testTrace
  rw [integral_finset_sum Finset.univ hs]
  simp only [torusTests_hessian he]
  simp only [integral_finset_sum Finset.univ (hi _),
    classicalTest, Equiv.symm_apply_apply, timePosition, Function.comp_apply]

theorem power (h : Test φ) (ht : ∀ᵐ z ∂μ, z.1 ∈ Icc 0 t) (e : Fin d → E) :
    Integrable (movingSum N (testPower e (testGradient φ))) μ ∧
    (∫ z, movingSum N (testPower e (testGradient φ)) z ∂μ) =
      scoreEnergy μ ((classicalTest e φ).lift N).grad := by
  have hi (i : Fin N) (_ : i ∈ Finset.univ) :
      Integrable (fun z => testPower e (testGradient φ) (z.1, z.2 i)) μ :=
    ((h.vector_top ht e i).mono_exponent (show (2 : ℝ≥0∞) ≤ ⊤ from le_top)).integrable_norm_pow
      (p := 2) (by decide)
  exact ⟨integrable_finset_sum _ hi, integral_finset_sum Finset.univ hi⟩

theorem fisher (h : Test φ) (ht : ∀ᵐ z ∂μ, z.1 ∈ Icc 0 t) (he : Orthonormal ℝ e)
    (hu : ∀ i, MemLp (u i) 2 μ) (hw : CoordinateScore μ u e) (a : ℝ) :
    -(2 * a) * (∫ z, movingSum N (testLap φ) z ∂μ) ≤ scoreEnergy μ u +
      a ^ 2 * ∫ z, movingSum N (testPower e (testGradient φ)) z ∂μ := by
  have hg := hw.gradient hu he ht ((classicalTest e φ).lift N)
    ⟨φ, h.smooth, h.periodic, rfl⟩
  rw [(h.lap ht he).2, (h.power ht e).2, hg, neg_mul_neg]
  exact tilted_square hu (fun i => (h.vector_top ht e i).mono_exponent le_top) a

end Test
end JabinWang.Inviscid
