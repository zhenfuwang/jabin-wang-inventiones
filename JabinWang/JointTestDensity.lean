import JabinWang.JointFisher
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# A common set of good times for joint gradient tests

Restrict a smooth periodic test and its chosen partial to the compact
configuration cube. The pairs of restrictions lie in a separable metric
space. A countable dense subset suffices for a common set of good times.
Both pairings are continuous in the uniform norm on each good slice.
-/

namespace JabinWang
open MeasureTheory Filter Set TopologicalSpace
open scoped Topology RealInnerProductSpace

private theorem simultaneous_ae {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    [SeparableSpace Y] {μ : Measure X} {F G : X → Y → ℝ}
    (h : ∀ y, ∀ᵐ x ∂μ, F x y = G x y)
    (hc : ∀ᵐ x ∂μ, Continuous (F x) ∧ Continuous (G x)) :
    ∀ᵐ x ∂μ, ∀ y, F x y = G x y := by
  obtain ⟨S, hS, hd⟩ := exists_countable_dense Y
  have he : ∀ᵐ x ∂μ, ∀ y ∈ S, F x y = G x y := (ae_ball_iff hS).mpr fun y _ => h y
  filter_upwards [he, hc] with x hx hxc
  exact fun y => closure_minimal (fun z hz => hx z hz) (isClosed_eq hxc.1 hxc.2) (hd y)

private theorem continuous_pairing {X K : Type*} [MeasurableSpace X]
    [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {μ : Measure X} {p : X → ℝ} {a : X → K} (ha : Measurable a) (hi : Integrable p μ) :
    Continuous (fun f : C(K, ℝ) => ∫ x, p x * f (a x) ∂μ) := by
  apply continuous_iff_continuousAt.mpr
  intro f
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖p x‖ * (‖f‖ + 1))
    (Eventually.of_forall fun g => hi.aestronglyMeasurable.mul
      (g.continuous.measurable.comp ha).aestronglyMeasurable) ?_
    (hi.norm.mul_const _) ?_
  · filter_upwards [continuous_norm.continuousAt.eventually
      (gt_mem_nhds (lt_add_one ‖f‖))] with g hg
    exact ae_of_all _ fun x => (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left ((g.norm_coe_le_norm _).trans (le_of_lt hg)) (norm_nonneg _))
  · refine ae_of_all _ fun x => ?_
    have hc : Continuous (fun g : C(K, ℝ) => g (a x)) := continuous_eval_const _
    exact hc.continuousAt.tendsto.const_mul (p x)

variable {N d : ℕ} {t : ℝ} {ρ : ℝ → (Fin N → Cell d) → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}

private theorem test_frac {φ : (Fin N → Cell d) → ℝ} (hφ : JointPeriodicTest φ)
    (x : Fin N → Cell d) : φ (fracCoords x) = φ x := by
  have he : fracCoords x + (fun i j => (⌊x i j⌋ : ℝ)) = x := by
    ext i j
    simp only [fracCoords, Pi.add_apply, Int.fract, sub_add_cancel]
  exact (hφ.2.1 (fun i j => ⌊x i j⌋) (fracCoords x)).symm.trans (congrArg φ he)

/-- The null set in the hypothesis may depend on both the coordinate
and the smooth test, with no given countable family of tests. -/
theorem jointGradient_of_testwise
    (hi : ∀ᵐ s ∂volume.restrict (Icc 0 t), Integrable (ρ s)
      (Measure.pi fun _ => torusVolume d))
    (hw : ∀ i j, ∀ᵐ s ∂volume.restrict (Icc 0 t),
      Integrable (fun x => ⟪w i (s, x), e j⟫) (Measure.pi fun _ => torusVolume d))
    (h : ∀ i j φ, JointPeriodicTest φ → ∀ᵐ s ∂volume.restrict (Icc 0 t),
      (∫ x, ρ s x * jointPartial i j φ x ∂Measure.pi fun _ => torusVolume d) =
      -(∫ x, ⟪w i (s, x), e j⟫ * φ x ∂Measure.pi fun _ => torusVolume d)) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), JointGradient ρ w e s := by
  let K := Icc (0 : Fin N → Cell d) 1
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let a : (Fin N → Cell d) → K := fun x => ⟨fracCoords x,
    fun _ _ => Int.fract_nonneg _, fun _ _ => (Int.fract_lt_one _).le⟩
  have ha : Measurable a := measurable_fracCoords.subtype_mk
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  let T := {φ : (Fin N → Cell d) → ℝ // JointPeriodicTest φ}
  let restrictTest : T → C(K, ℝ) := fun φ =>
    ⟨fun x => φ.val x.val, φ.property.1.continuous.comp continuous_subtype_val⟩
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  let R : T → C(K, ℝ) × C(K, ℝ) := fun φ =>
    (restrictTest ⟨_, partial_joint φ.property i j⟩, restrictTest φ)
  let F := fun (s : ℝ) (y : range R) => ∫ x, ρ s x * y.val.1 (a x) ∂m
  let G := fun (s : ℝ) (y : range R) => -(∫ x, ⟪w i (s, x), e j⟫ * y.val.2 (a x) ∂m)
  have hF (φ : T) (s) : F s ⟨R φ, mem_range_self φ⟩ =
      ∫ x, ρ s x * jointPartial i j φ.val x ∂m := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    exact congrArg (ρ s x * ·) (test_frac (partial_joint φ.property i j) x)
  have hG (φ : T) (s) : G s ⟨R φ, mem_range_self φ⟩ =
      -(∫ x, ⟪w i (s, x), e j⟫ * φ.val x ∂m) := by
    refine congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun x => ?_))
    exact congrArg (⟪w i (s, x), e j⟫ * ·) (test_frac φ.property x)
  have he (y : range R) : ∀ᵐ s ∂volume.restrict (Icc 0 t), F s y = G s y := by
    obtain ⟨y, φ, rfl⟩ := y
    filter_upwards [h i j _ φ.property] with s hs
    exact (hF φ s).trans (hs.trans (hG φ s).symm)
  have hc : ∀ᵐ s ∂volume.restrict (Icc 0 t), Continuous (F s) ∧ Continuous (G s) := by
    filter_upwards [hi, hw i j] with s hs hs'
    exact ⟨(continuous_pairing ha hs).comp (continuous_fst.comp continuous_subtype_val),
      ((continuous_pairing ha hs').comp (continuous_snd.comp continuous_subtype_val)).neg⟩
  filter_upwards [simultaneous_ae he hc] with s hs
  intro φ hφ
  let ψ : T := ⟨φ, hφ⟩
  exact (hF ψ s).symm.trans ((hs _).trans (hG ψ s))

end JabinWang
