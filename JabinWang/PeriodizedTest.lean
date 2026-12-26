import JabinWang.PeriodicTest
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Periodization of compactly supported tests

The lattice sum of a smooth test with compact support is locally a
finite sum. Partitioning its support by the half-open cells then gives
the same pairing with every integrable periodic coefficient.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ContDiff Topology

variable {d : ℕ} {ψ : Cell d → ℝ}

private def latticeShift (a : Fin d → ℤ) : Cell d := fun j => a j

/-- Sum all integer translates of a compactly supported test. -/
noncomputable def periodized (ψ : Cell d → ℝ) (x : Cell d) : ℝ :=
  ∑' a : Fin d → ℤ, ψ (x + latticeShift a)

/-- A single finite family of translates suffices on each compact set. -/
private theorem finite_shifts (hs : HasCompactSupport ψ) {K : Set (Cell d)} (hK : IsCompact K) :
    ∃ A : Finset (Fin d → ℤ), ∀ x ∈ K, ∀ a ∉ A, ψ (x + latticeShift a) = 0 := by
  classical
  have hd := (hs.prod hK).image (continuous_fst.sub continuous_snd)
  obtain ⟨R, hR⟩ := hd.isBounded.subset_closedBall 0
  let S := univ.pi (fun _ : Fin d => Icc ⌊-R⌋ ⌊R⌋)
  have hS : S.Finite := Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine ⟨hS.toFinset, fun x hx a ha => ?_⟩
  by_contra hn
  have hv : latticeShift a ∈ Metric.closedBall (0 : Cell d) R :=
    hR ⟨(x + latticeShift a, x), ⟨subset_tsupport ψ hn, hx⟩, add_sub_cancel_left _ _⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hv
  apply ha
  rw [Set.Finite.mem_toFinset]
  intro j _
  have hj := (norm_le_pi_norm (latticeShift a) j).trans hv
  rw [Real.norm_eq_abs, abs_le] at hj
  simpa only [latticeShift, Int.floor_intCast] using
    And.intro (Int.floor_mono hj.1) (Int.floor_mono hj.2)

theorem periodized_smooth (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) :
    PeriodicTest (periodized ψ) := by
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro x
    obtain ⟨A, hA⟩ := finite_shifts hs (isCompact_closedBall x 1)
    have hd : ContDiff ℝ ∞ (fun y => ∑ a ∈ A, ψ (y + latticeShift a)) :=
      ContDiff.sum fun a _ => hψ.comp (contDiff_id.add contDiff_const)
    apply hd.contDiffAt.congr_of_eventuallyEq
    filter_upwards [Metric.closedBall_mem_nhds x zero_lt_one] with y hy
    exact tsum_eq_sum (hA y hy)
  · intro b x
    change periodized ψ (x + latticeShift b) = _
    refine Eq.trans ?_ ((Equiv.addLeft b).tsum_eq (fun a => ψ (x + latticeShift a)))
    refine tsum_congr fun a => ?_
    have he : latticeShift (b + a) = latticeShift b + latticeShift a := by
      ext j
      simp [latticeShift]
    rw [add_assoc, ← he]
    rfl

/-- A finite family of translates computes both the periodization and
its derivative near a point. Every omitted translate vanishes on a
neighborhood, so its derivative is zero there as well. -/
theorem cellPartial_periodized (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) (j : Fin d) :
    cellPartial j (periodized ψ) = periodized (cellPartial j ψ) := by
  funext x
  obtain ⟨A, hA⟩ := finite_shifts hs (isCompact_closedBall x 1)
  have he : periodized ψ =ᶠ[𝓝 x] fun y => ∑ a ∈ A, ψ (y + latticeShift a) := by
    filter_upwards [Metric.closedBall_mem_nhds x zero_lt_one] with y hy
    exact tsum_eq_sum (hA y hy)
  have hz (a : Fin d → ℤ) (ha : a ∉ A) : cellPartial j ψ (x + latticeShift a) = 0 := by
    have hv : (fun y => ψ (y + latticeShift a)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [Metric.closedBall_mem_nhds x zero_lt_one] with y hy
      exact hA y hy a ha
    rw [cellPartial, ← fderiv_comp_add_right, hv.fderiv_eq]
    simp
  have hd (a : Fin d → ℤ) (_ : a ∈ A) :
      DifferentiableAt ℝ (fun y => ψ (y + latticeShift a)) x :=
    (differentiableAt_comp_add_right _).mpr (hψ.differentiable (by simp) _)
  rw [cellPartial, he.fderiv_eq, fderiv_fun_sum hd, ContinuousLinearMap.sum_apply,
    periodized, tsum_eq_sum hz]
  simp only [fderiv_comp_add_right, cellPartial]

private def testCell (d : ℕ) : Set (Cell d) := univ.pi fun _ => Ico (0 : ℝ) 1

private def shiftedCell (a : Fin d → ℤ) : Set (Cell d) :=
  (· + latticeShift a) '' testCell d

private theorem shiftedCell_floor {a : Fin d → ℤ} {x : Cell d} (hx : x ∈ shiftedCell a) :
    (fun j => ⌊x j⌋) = a := by
  obtain ⟨y, hy, rfl⟩ := hx
  funext j
  simp only [Pi.add_apply, latticeShift, Int.floor_add_intCast, Int.floor_eq_zero_iff.mpr
    (hy j (mem_univ _)), zero_add]

/-- Unfolding the periodized test recovers the pairing on the full cover. -/
theorem periodized_pairing (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ)
    (g : Cell d → ℝ)
    (hp : ∀ a : Fin d → ℤ, Function.Periodic g (fun j => (a j : ℝ)))
    (hi : Integrable g (torusVolume d)) :
    (∫ x, g x * ψ x) = ∫ x, g x * periodized ψ x ∂torusVolume d := by
  let K := univ.pi (fun _ : Fin d => Icc (0 : ℝ) 1)
  obtain ⟨A, hA⟩ := finite_shifts hs (show IsCompact K from isCompact_univ_pi fun _ => isCompact_Icc)
  have hK : testCell d ⊆ K := fun _ hx j hj => Ico_subset_Icc_self (hx j hj)
  have hS : MeasurableSet (testCell d) := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have he (a : Fin d → ℤ) : MeasurableEmbedding (· + latticeShift a) :=
    (Homeomorph.addRight _).isClosedEmbedding.measurableEmbedding
  have hpair (a : Fin d → ℤ) :
      Integrable (fun x => g x * ψ (x + latticeShift a)) (torusVolume d) := by
    obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hψ.continuous
    refine (hi.norm.mul_const C).mono'
      (hi.1.mul (hψ.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  have hshift (a : Fin d → ℤ) : (fun x => g x * ψ x) ∘ (· + latticeShift a) =
      fun x => g x * ψ (x + latticeShift a) := by
    funext x
    exact congrArg (· * ψ (x + latticeShift a)) (hp a x)
  have hcell (a : Fin d → ℤ) : IntegrableOn (fun x => g x * ψ x) (shiftedCell a) volume := by
    have ht := (measurePreserving_add_right volume (latticeShift a)).restrict_image_emb
      (he a) (testCell d)
    apply (ht.integrable_comp_emb (he a)).mp
    rw [hshift]
    exact hpair a
  calc
    _ = ∫ x in ⋃ a ∈ A, shiftedCell a, g x * ψ x := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      let a := fun j => ⌊x j⌋
      have hy : x - latticeShift a ∈ testCell d :=
        fun j _ => ⟨Int.fract_nonneg (x j), Int.fract_lt_one (x j)⟩
      have ha : a ∉ A := fun ha =>
        hx (mem_iUnion₂.mpr ⟨a, ha, x - latticeShift a, hy, sub_add_cancel _ _⟩)
      have hz := hA _ (hK hy) a ha
      rw [sub_add_cancel] at hz
      exact mul_eq_zero_of_right _ hz
    _ = ∑ a ∈ A, ∫ x in shiftedCell a, g x * ψ x := by
      refine integral_biUnion_finset A (fun a _ => (he a).measurableSet_image' hS) ?_
        (fun a _ => hcell a)
      intro a _ b _ hab
      exact disjoint_left.mpr fun _ ha hb => hab ((shiftedCell_floor ha).symm.trans
        (shiftedCell_floor hb))
    _ = ∑ a ∈ A, ∫ x, g x * ψ (x + latticeShift a) ∂torusVolume d := by
      apply Finset.sum_congr rfl
      intro a _
      have ht := (measurePreserving_add_right volume (latticeShift a)).restrict_image_emb
        (he a) (testCell d)
      exact (ht.integral_comp (he a) (fun x => g x * ψ x)).symm.trans
        (congrArg (fun u : Cell d → ℝ => ∫ x, u x ∂torusVolume d) (hshift a))
    _ = _ := by
      rw [← integral_finset_sum A (fun a _ => hpair a)]
      refine setIntegral_congr_fun hS fun x hx => ?_
      dsimp only [periodized]
      rw [tsum_eq_sum (hA x (hK hx)), Finset.mul_sum]

/-- The same periodic test works for every periodic coefficient in L¹
on the cell. The coefficient need not be continuous. -/
theorem exists_periodized_test (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) :
    ∃ φ : Cell d → ℝ, PeriodicTest φ ∧ ∀ g : Cell d → ℝ,
      (∀ a : Fin d → ℤ, Function.Periodic g (fun j => (a j : ℝ))) →
      Integrable g (torusVolume d) →
      (∫ x, g x * ψ x) = ∫ x, g x * φ x ∂torusVolume d := by
  exact ⟨periodized ψ, periodized_smooth hψ hs, periodized_pairing hψ hs⟩

/-- Some translate of the bump equals one at every point, since its
inner ball contains the whole unit cell in the sup norm. -/
private theorem periodized_bump_pos (B : ContDiffBump (0 : Cell d)) (hr : 1 ≤ B.rIn)
    (x : Cell d) : 0 < periodized B x := by
  let a := fun j => -⌊x j⌋
  have hmem : x + latticeShift a ∈ Metric.closedBall (0 : Cell d) B.rIn := by
    rw [Metric.mem_closedBall, dist_zero_right]
    apply le_trans _ hr
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
    have he : (x + latticeShift a) j = Int.fract (x j) := by
      simp [latticeShift, a, Int.fract, sub_eq_add_neg]
    rw [he, Real.norm_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  obtain ⟨A, hA⟩ := finite_shifts B.hasCompactSupport (isCompact_singleton (x := x))
  have hone := B.one_of_mem_closedBall hmem
  have ha : a ∈ A := by
    by_contra hn
    exact one_ne_zero (hone.symm.trans (hA x rfl a hn))
  rw [periodized, tsum_eq_sum (hA x rfl)]
  exact (zero_lt_one.trans_eq hone.symm).trans_le
    (Finset.single_le_sum (f := fun b => B (x + latticeShift b)) (fun _ _ => B.nonneg) ha)

/-- Multiplying by the bump normalized by its lattice sum gives a smooth
compactly supported lift whose periodization is the prescribed test. -/
theorem PeriodicTest.exists_compact_lift {φ : Cell d → ℝ} (hφ : PeriodicTest φ) :
    ∃ ψ : Cell d → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ periodized ψ = φ := by
  let B : ContDiffBump (0 : Cell d) :=
    ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hb := periodized_smooth (ψ := B) B.contDiff B.hasCompactSupport
  have hn (x : Cell d) : periodized B x ≠ 0 := (periodized_bump_pos B le_rfl x).ne'
  refine ⟨fun x => (φ x / periodized B x) * B x, (hφ.1.div hb.1 hn).mul B.contDiff,
    B.hasCompactSupport.mul_left, ?_⟩
  funext x
  have he (a : Fin d → ℤ) :
      φ (x + latticeShift a) / periodized B (x + latticeShift a) = φ x / periodized B x :=
    congrArg₂ (· / ·) (hφ.2 a x) (hb.2 a x)
  rw [periodized]
  simp_rw [he, tsum_mul_left]
  exact div_mul_cancel₀ _ (hn x)

end JabinWang
