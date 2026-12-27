import JabinWang.WeightedTests
import JabinWang.MarginalDensity

/-!
# The two-particle test space in (10)

Use a periodic lift and distributional derivatives in the first
position only. Both the value and Euclidean gradient length are
controlled by one L² time envelope. A bound on derivatives in the
second position is unnecessary.
-/

namespace JabinWang
open MeasureTheory Filter Set
open scoped Topology ContDiff

variable {d : ℕ}

structure PairSlice (φ : (Fin 2 → Cell d) → ℝ) (D : Fin d → (Fin 2 → Cell d) → ℝ)
    (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  measurable : Measurable φ
  gradient : ∀ j, Measurable (D j)
  periodic : ∀ a : Fin 2 → Fin d → ℤ, Function.Periodic φ (fun i j => (a i j : ℝ))
  weak : ∀ j, WeakPartial volume φ (D j) (Pi.single 0 (Pi.single j 1))
  bound : ∀ᵐ x ∂volume, |φ x| ≤ M ∧ ∑ j, D j x ^ 2 ≤ M ^ 2

structure PairRegular (φ : ℝ → (Fin 2 → Cell d) → ℝ)
    (D : Fin d → ℝ → (Fin 2 → Cell d) → ℝ) (M : ℝ → ℝ) (t : ℝ) : Prop where
  measurable : Measurable (Function.uncurry φ)
  gradient : ∀ j, Measurable (Function.uncurry (D j))
  envelope : Measurable M
  square : IntegrableOn (fun u => M u ^ 2) (Ioc 0 t)
  slice : ∀ᵐ u ∂volume.restrict (Icc 0 t), PairSlice (φ u) (fun j => D j u) (M u)

/-- The unit ball used for the numerical estimate. -/
structure PairSobolev (φ : ℝ → (Fin 2 → Cell d) → ℝ)
    (D : Fin d → ℝ → (Fin 2 → Cell d) → ℝ) (M : ℝ → ℝ) (t : ℝ) : Prop
    extends PairRegular φ D M t where
  unit : (∫ u in Ioc 0 t, M u ^ 2) ≤ 1

variable {φ : (Fin 2 → Cell d) → ℝ} {D : Fin d → (Fin 2 → Cell d) → ℝ} {M : ℝ}

/-- The product of torus volumes is the restriction of the ambient
measure to the product of fundamental cells. -/
theorem joint_volume_ac (N d : ℕ) :
    Measure.pi (fun _ : Fin N => torusVolume d) ≪ (volume : Measure (Fin N → Cell d)) := by
  let S := univ.pi (fun _ : Fin d => Ico (0 : ℝ) 1)
  have he : Measure.pi (fun _ : Fin N => torusVolume d) =
      volume.restrict (univ.pi fun _ : Fin N => S) :=
    (Measure.restrict_pi_pi (fun _ : Fin N => (volume : Measure (Cell d))) (fun _ => S)).symm
  rw [he]
  exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self

theorem PairSlice.component (h : PairSlice φ D M) (j : Fin d) :
    ∀ᵐ x ∂volume, |D j x| ≤ M := by
  filter_upwards [h.bound] with x hx
  refine le_of_sq_le_sq ?_ h.nonneg
  rw [sq_abs]
  exact (Finset.single_le_sum (f := fun k => D k x ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans hx.2

private theorem pair_smoothing {f : (Fin 2 → Cell d) → ℝ} (hM : 0 ≤ M)
    (hm : Measurable f) (hb : ∀ᵐ x ∂volume, |f x| ≤ M) :
    LocallyIntegrable f volume ∧ (∀ n x, |smoothSeq volume f n x| ≤ M) ∧
      ∀ᵐ x ∂volume, Tendsto (fun n => smoothSeq volume f n x) atTop (𝓝 (f x)) := by
  letI : (volume : Measure (Fin 2 → Cell d)).IsAddHaarMeasure := .mk
  have hl : LocallyIntegrable f volume :=
    (locallyIntegrable_const M).mono hm.aestronglyMeasurable
      (hb.mono fun _ hx => hx.trans (Real.le_norm_self _))
  refine ⟨hl, ?_, smoothSeq_ae hl⟩
  intro n x
  let g := fun y => if |f y| ≤ M then f y else 0
  have hg (y) : ‖g y‖ ≤ M := by
    rw [Real.norm_eq_abs]
    unfold g
    split
    · assumption
    · simpa using hM
  have he : smoothSeq volume f n x = smoothSeq volume g n x := by
    rw [smoothSeq, smoothSeq, mollify, mollify, convolution_eq_swap, convolution_eq_swap]
    refine integral_congr_ae ?_
    filter_upwards [hb] with y hy
    simp only [g, if_pos hy]
  rw [he, ← Real.norm_eq_abs]
  exact smoothSeq_bound hg n x

/-- Approximate a weak test and its first-position derivative by
smooth joint tests with uniform bounds on the two quantities. -/
theorem PairSlice.approximation (h : PairSlice φ D M) (j : Fin d) :
    ∃ ψ : ℕ → (Fin 2 → Cell d) → ℝ, (∀ n, JointPeriodicTest (ψ n)) ∧
      (∀ n x, |ψ n x| ≤ M ∧ |jointPartial 0 j (ψ n) x| ≤ M) ∧
      ∀ᵐ x ∂volume, Tendsto (fun n => ψ n x) atTop (𝓝 (φ x)) ∧
        Tendsto (fun n => jointPartial 0 j (ψ n) x) atTop (𝓝 (D j x)) := by
  letI : (volume : Measure (Fin 2 → Cell d)).IsAddHaarMeasure := .mk
  obtain ⟨hl, hb, hv⟩ := pair_smoothing h.nonneg h.measurable (h.bound.mono fun _ hx => hx.1)
  obtain ⟨_, hc, hw⟩ := pair_smoothing h.nonneg (h.gradient j) (h.component j)
  have he (n x) : jointPartial 0 j (smoothSeq volume φ n) x = smoothSeq volume (D j) n x :=
    (h.weak j).smoothSeq hl n x
  refine ⟨smoothSeq volume φ, fun n => ⟨smoothSeq_smooth hl n,
    fun a => smoothSeq_periodic (h.periodic a) n, M, hb n⟩, ?_, ?_⟩
  · exact fun n x => ⟨hb n x, (congrArg abs (he n x)).trans_le (hc n x)⟩
  · simp only [he]
    exact hv.and hw

end JabinWang
