import JabinWang.WeakMollification
import JabinWang.DominatedTests

/-!
# Smooth approximation of periodic tests

A single sequence of normalized bumps preserves all periods and commutes
with each weak partial derivative. Almost-everywhere convergence suffices
for interior norms under absolutely continuous measures. For time traces
we use pointwise convergence at every point of a continuous test instead.
-/

namespace JabinWang
open MeasureTheory Filter ContinuousLinearMap
open scoped Topology ContDiff

/-- Outer radius `1 / (n + 1)` and inner radius half as large. -/
noncomputable def smallBump (G : Type*) [NormedAddCommGroup G] (n : ℕ) :
    ContDiffBump (0 : G) where
  rIn := 1 / ((n : ℝ) + 1) / 2
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := half_lt_self (by positivity)

variable {G : Type*} [NormedAddCommGroup G]

theorem smallBump_tendsto (G : Type*) [NormedAddCommGroup G] :
    Tendsto (fun n => (smallBump G n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

variable [NormedSpace ℝ G] [MeasurableSpace G] [FiniteDimensional ℝ G]
  {μ : Measure G} {f g : G → ℝ} {v : G} {C : ℝ}

/-- Mollifications of the lift of a scalar test or one of its derivatives. -/
noncomputable def smoothSeq (μ : Measure G) (f : G → ℝ) (n : ℕ) : G → ℝ :=
  mollify μ (smallBump G n) f

/-- Periodicity is preserved for every translation that is a period of `f`. -/
theorem smoothSeq_periodic (h : Function.Periodic f v) (n : ℕ) :
    Function.Periodic (smoothSeq μ f n) v := by
  intro x
  rw [smoothSeq, mollify, convolution_def, convolution_def]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [add_sub_right_comm, h (x - y)]

variable [BorelSpace G] [μ.IsAddHaarMeasure]

theorem smoothSeq_smooth (hf : LocallyIntegrable f μ) (n : ℕ) :
    ContDiff ℝ ∞ (smoothSeq μ f n) :=
  mollify_smooth _ hf

theorem WeakPartial.smoothSeq (h : WeakPartial μ f g v) (hf : LocallyIntegrable f μ)
    (n : ℕ) (x : G) :
    fderiv ℝ (JabinWang.smoothSeq μ f n) x v = JabinWang.smoothSeq μ g n x :=
  h.mollify _ hf x

/-- Convolution with the normalized nonnegative bump preserves an upper
bound on the norm. -/
theorem smoothSeq_bound (hb : ∀ x, ‖f x‖ ≤ C) (n : ℕ) (z : G) :
    ‖smoothSeq μ f n z‖ ≤ C := by
  let φ := smallBump G n
  rw [smoothSeq, mollify, convolution_def]
  refine (norm_integral_le_of_norm_le ((φ.integrable_normed (μ := μ)).mul_const C) ?_).trans_eq ?_
  · refine ae_of_all _ fun y => ?_
    rw [lsmul_apply, norm_smul, Real.norm_of_nonneg (φ.nonneg_normed y)]
    exact mul_le_mul_of_nonneg_left (hb _) (φ.nonneg_normed _)
  · rw [integral_mul_const, φ.integral_normed, one_mul]

/-- Almost-everywhere convergence for the ambient Haar measure. -/
theorem smoothSeq_ae (hf : LocallyIntegrable f μ) :
    ∀ᵐ z ∂μ, Tendsto (fun n => smoothSeq μ f n z) atTop (𝓝 (f z)) := by
  refine ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := smallBump G) (K := 2) (smallBump_tendsto G) ?_ hf
  exact Eventually.of_forall fun n => by dsimp [smallBump]; linarith

open scoped ENNReal

/-- A common envelope suffices for strong convergence under a measure
absolutely continuous with respect to the ambient Haar measure. -/
theorem smoothSeq_lp {ν : Measure G} {p : ℝ≥0∞} {b : G → ℝ}
    (hν : ν ≪ μ) (hp : p ≠ 0) (hp' : p ≠ ⊤) (hf : LocallyIntegrable f μ)
    (hb : MemLp b p ν) (hbound : ∀ n, ∀ᵐ z ∂ν, ‖smoothSeq μ f n z‖ ≤ b z) :
    LpApproximation ν p (smoothSeq μ f) f :=
  .of_dominated hp hp' (fun n => (smoothSeq_smooth hf n).continuous.aestronglyMeasurable)
    hb hbound (hν.ae_le (smoothSeq_ae hf))

theorem smoothSeq_lp_bounded {ν : Measure G} [IsFiniteMeasure ν] {p : ℝ≥0∞}
    (hν : ν ≪ μ) (hp : p ≠ 0) (hp' : p ≠ ⊤) (hf : LocallyIntegrable f μ)
    (hb : ∀ x, ‖f x‖ ≤ C) : LpApproximation ν p (smoothSeq μ f) f :=
  smoothSeq_lp hν hp hp' hf (memLp_const C) (fun n => ae_of_all _ (smoothSeq_bound hb n))

/-- Pointwise convergence of continuous tests also gives strong convergence
on a time slice. No absolute continuity of the slice measure is needed. -/
theorem smoothSeq_trace {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y]
    {ν : Measure Y} [IsFiniteMeasure ν] {ι : Y → G}
    (hι : Continuous ι) (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ C) :
    LpApproximation ν 1 (fun n => smoothSeq μ f n ∘ ι) (f ∘ ι) := by
  refine .of_dominated one_ne_zero ENNReal.one_ne_top (fun n => ?_) (memLp_const C)
    (fun n => ae_of_all _ fun y => smoothSeq_bound hb n (ι y)) ?_
  · exact ((smoothSeq_smooth (μ := μ) hf.locallyIntegrable n).continuous.comp hι).aestronglyMeasurable
  · exact ae_of_all _ fun y =>
      ContDiffBump.convolution_tendsto_right_of_continuous
        (μ := μ) (φ := smallBump G) (smallBump_tendsto G) hf (ι y)

end JabinWang
