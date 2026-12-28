import JabinWang.PeriodizedTest
import JabinWang.KernelDecomposition
import JabinWang.PeriodicSmoothing

/-!
# Intrinsic regularization of the kernel

Test the distribution against a periodized reflected bump. Unfolding the
periodization identifies this regularization with the ordinary smoothing
of any choice of potentials. Reflection cancels the sign from distributional
differentiation for both the kernel and its divergence.
-/

namespace JabinWang
open MeasureTheory ContinuousLinearMap
open scoped ContDiff

variable {d : ℕ} {k : Cell d → ℝ} {K : ℝ}

/-- Smooth a periodic distribution at a prescribed scale and position. -/
noncomputable def regularizedAction {ι : Type*} (κ : CellAction d ι) (i : ι)
    (n : ℕ) (x : Cell d) : ℝ :=
  κ i (periodized (fun y => (smallBump (Cell d) n).normed volume (x - y)))

private theorem potential_local (hm : Measurable k) (hb : ∀ x, |k x| ≤ K) :
    LocallyIntegrable k volume :=
  (locallyIntegrable_const K).mono hm.aestronglyMeasurable
    (ae_of_all _ fun x => (hb x).trans (Real.le_norm_self _))

/-- Smoothing a bounded periodic potential gives an admissible torus test. -/
theorem smoothSeq_potential (hm : Measurable k)
    (hp : ∀ b : Fin d → ℤ, Function.Periodic k (fun j => (b j : ℝ)))
    (hb : ∀ x, |k x| ≤ K) (n : ℕ) : PeriodicTest (smoothSeq volume k n) :=
  ⟨smoothSeq_smooth (potential_local hm hb) n, fun b => smoothSeq_periodic (hp b) n⟩

private noncomputable def reflectedBump (n : ℕ) (x y : Cell d) : ℝ :=
  (smallBump (Cell d) n).normed volume (x - y)

private theorem reflectedBump_smooth (n : ℕ) (x : Cell d) :
    ContDiff ℝ ∞ (reflectedBump n x) :=
  (smallBump (Cell d) n).contDiff_normed.comp (contDiff_const.sub contDiff_id)

private theorem reflectedBump_compact (n : ℕ) (x : Cell d) :
    HasCompactSupport (reflectedBump n x) :=
  ((smallBump (Cell d) n).hasCompactSupport_normed (μ := volume)).comp_homeomorph
    (Homeomorph.subLeft x)

private theorem reflectedBump_pair (hm : Measurable k)
    (hp : ∀ b : Fin d → ℤ, Function.Periodic k (fun j => (b j : ℝ)))
    (hb : ∀ x, |k x| ≤ K) (n : ℕ) (x : Cell d) :
    (∫ y, k y * periodized (reflectedBump n x) y ∂torusVolume d) = smoothSeq volume k n x := by
  have hi : Integrable k (torusVolume d) :=
    Integrable.of_bound hm.aestronglyMeasurable K (ae_of_all _ hb)
  rw [← periodized_pairing (reflectedBump_smooth n x) (reflectedBump_compact n x) k hp hi,
    smoothSeq, mollify, convolution_eq_swap]
  simp only [reflectedBump, lsmul_apply, smul_eq_mul, mul_comm]

/-- A distribution represented by a bounded periodic function has ordinary
mollification as its intrinsic regularization. -/
theorem regularizedAction_of_function {ι : Type*} {κ : CellAction d ι} {a : ι}
    (hκ : ∀ φ, PeriodicTest φ → κ a φ = ∫ x, k x * φ x ∂torusVolume d)
    (hm : Measurable k)
    (hp : ∀ b : Fin d → ℤ, Function.Periodic k (fun j => (b j : ℝ)))
    (hb : ∀ x, |k x| ≤ K) (n : ℕ) :
    regularizedAction κ a n = smoothSeq volume k n := by
  funext x
  change κ a (periodized (reflectedBump n x)) = _
  rw [hκ _ (periodized_smooth (reflectedBump_smooth n x) (reflectedBump_compact n x)),
    reflectedBump_pair hm hp hb]

private theorem reflectedBump_partial (hm : Measurable k)
    (hp : ∀ b : Fin d → ℤ, Function.Periodic k (fun j => (b j : ℝ)))
    (hb : ∀ x, |k x| ≤ K) (n : ℕ) (x : Cell d) (j : Fin d) :
    (∫ y, k y * cellPartial j (periodized (reflectedBump n x)) y ∂torusVolume d) =
      -cellPartial j (smoothSeq volume k n) x := by
  have hi : Integrable k (torusVolume d) :=
    Integrable.of_bound hm.aestronglyMeasurable K (ae_of_all _ hb)
  have hd := reflectedBump_smooth n x
  have hc := reflectedBump_compact n x
  have hd' : ContDiff ℝ ∞ (cellPartial j (reflectedBump n x)) :=
    (hd.fderiv_right (by simp)).clm_apply contDiff_const
  have hc' : HasCompactSupport (cellPartial j (reflectedBump n x)) := hc.fderiv_apply ℝ _
  let B := (smallBump (Cell d) n).normed volume
  have hB : ContDiff ℝ ∞ B := (smallBump (Cell d) n).contDiff_normed
  have he (y : Cell d) :
      cellPartial j (reflectedBump n x) y = -fderiv ℝ B (x - y) (Pi.single j 1) := by
    have hder : HasFDerivAt (reflectedBump n x)
        ((fderiv ℝ B (x - y)).comp (-ContinuousLinearMap.id ℝ (Cell d))) y :=
      (hB.differentiable (by simp) (x - y)).hasFDerivAt.comp y
        ((hasFDerivAt_id (𝕜 := ℝ) y).const_sub x)
    simp [cellPartial, hder.fderiv]
  rw [cellPartial_periodized hd hc, ← periodized_pairing hd' hc' k hp hi]
  simp_rw [he, mul_neg, integral_neg]
  rw [cellPartial, smoothSeq, fderiv_mollify _ (potential_local hm hb)]

/-- Regularization commutes with the divergence of any bounded potential.
No condition on the other rows or on a second divergence is needed. -/
theorem regularizedAction_of_potential {ι : Type*} {A : CellAction d ι} {a : ι}
    {V : Fin d → Cell d → ℝ}
    (ha : ∀ φ, PeriodicTest φ → A a φ =
      -(∑ j, ∫ y, V j y * cellPartial j φ y ∂torusVolume d))
    (hm : ∀ j, Measurable (V j))
    (hp : ∀ j, ∀ b : Fin d → ℤ, Function.Periodic (V j) (fun l => (b l : ℝ)))
    (hb : ∀ j x, |V j x| ≤ K) (n : ℕ) (x : Cell d) :
    regularizedAction A a n x =
      ∑ j, cellPartial j (smoothSeq volume (V j) n) x := by
  change A a (periodized (reflectedBump n x)) = _
  rw [ha _ (periodized_smooth (reflectedBump_smooth n x) (reflectedBump_compact n x))]
  simp_rw [fun j => reflectedBump_partial (hm j) (hp j) (hb j) n x j, Finset.sum_neg_distrib, neg_neg]

variable {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ}
  {U : Fin d → Cell d → ℝ}

/-- The regularized kernel is the smooth vector potential plus the
row-wise divergence of the smooth matrix potential. -/
theorem KernelSplit.regularized (hk : KernelSplit κ W U K) (i : Fin d) (n : ℕ) (x : Cell d) :
    regularizedAction κ i n x =
      smoothSeq volume (U i) n x + ∑ j, cellPartial j (smoothSeq volume (W i j) n) x := by
  change κ i (periodized (reflectedBump n x)) = _
  rw [hk.action i _ (periodized_smooth (reflectedBump_smooth n x) (reflectedBump_compact n x)),
    reflectedBump_pair (hk.vector_meas i) (hk.vector_per i) (hk.vector_bound i)]
  simp_rw [fun j => reflectedBump_partial (hk.matrix_meas i j) (hk.matrix_per i j)
    (hk.matrix_bound i j) n x j, Finset.sum_neg_distrib, sub_neg_eq_add]

/-- The regularized distributional divergence can be calculated with
the same vector potential, independently of the matrix potential. -/
theorem KernelSplit.regularized_div (hk : KernelSplit κ W U K) (n : ℕ) (x : Cell d) :
    regularizedAction (kernelDiv κ) () n x =
      ∑ j, cellPartial j (smoothSeq volume (U j) n) x :=
  regularizedAction_of_potential hk.divergence hk.vector_meas hk.vector_per hk.vector_bound n x

end JabinWang
