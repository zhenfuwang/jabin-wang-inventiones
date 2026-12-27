import JabinWang.VortexField
import JabinWang.VortexParts
import JabinWang.DivergenceFreeKernel

/-!
# The regular correction in the Biot–Savart kernel

A correction on the closed centered square need not itself extend
smoothly across the seam. The normal component must have matching
traces. Tangential jumps can cancel those of the singular part.
-/

namespace JabinWang.Vortex
open MeasureTheory Set Finset

variable {f : Cell 2 → ℝ} {R : Fin 2 → Cell 2 → ℝ} {B : ℝ}

noncomputable def lift (f : Cell 2 → ℝ) (x : Cell 2) := f (displacement x)

theorem lift_periodic (f : Cell 2 → ℝ) (b : Fin 2 → ℤ) :
    Function.Periodic (lift f) (fun j => (b j : ℝ)) := by
  intro x
  simp only [lift, displacement_periodic b x]

theorem lift_integrable (h : Continuous f) : Integrable (lift f) (torusVolume 2) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := fun _ : Fin 2 => -(1 / 2 : ℝ))
    (b := fun _ => 1 / 2)).exists_bound_of_continuousOn h.continuousOn
  exact Integrable.of_bound (h.measurable.comp displacement_measurable).aestronglyMeasurable C
    (ae_of_all _ fun x => hC _ (displacement_mem x))

theorem lift_partial_continuous (h : ContDiff ℝ 1 f) (j : Fin 2) :
    Continuous (cellPartial j f) := (h.continuous_fderiv le_rfl).clm_apply continuous_const

theorem lift_partial (h : ContDiff ℝ 1 f) (j : Fin 2)
    (he : ∀ y : Cell 1, f (j.insertNth (α := fun _ => ℝ) (-(1 / 2)) y) =
      f (j.insertNth (α := fun _ => ℝ) (1 / 2) y)) :
    TorusPartial (lift f) (lift (cellPartial j f)) j := by
  apply partial_of_sections (n := 1) j (lift_integrable h.continuous)
    (lift_integrable (lift_partial_continuous h j))
  refine ae_of_all _ fun y => ?_
  let w : Cell 1 := fun l => centered (y l)
  let X := fun s => j.insertNth (α := fun _ => ℝ) s w
  have ha (s : ℝ) : X s = X 0 + s • (Pi.single j 1 : Cell 2) := by
    funext i
    by_cases hi : i = j
    · subst i
      simp [X]
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hi
      simp [X, Fin.succAbove_ne]
  have hx (s : ℝ) : HasDerivAt X (Pi.single j 1 : Cell 2) s := by
    have hh := ((hasDerivAt_id' s).smul_const (Pi.single j 1 : Cell 2)).const_add (X 0)
    rw [one_smul] at hh
    exact (funext ha).symm ▸ hh
  have hb (s : ℝ) : displacement (j.insertNth (α := fun _ => ℝ) s y) = X (centered s) := by
    funext i
    by_cases hi : i = j
    · subst i
      simp [X, displacement]
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hi
      simp [X, displacement, w]
  refine ⟨fun s => f (X s), fun s => cellPartial j f (X s),
    fun s => (h.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt s (hx s),
    (lift_partial_continuous h j).comp (continuous_iff_continuousAt.mpr fun s => (hx s).continuousAt),
    he _, fun s => congrArg f (hb s), fun s => congrArg _ (hb s)⟩

structure Correction (R : Fin 2 → Cell 2 → ℝ) : Prop where
  regular : ∀ i, ContDiff ℝ 1 (R i)
  normal : ∀ i (y : Cell 1), R i (i.insertNth (α := fun _ => ℝ) (-(1 / 2)) y) =
    R i (i.insertNth (α := fun _ => ℝ) (1 / 2) y)
  divergence : ∀ x ∈ Icc (fun _ : Fin 2 => -(1 / 2 : ℝ)) (fun _ => 1 / 2),
    ∑ i, cellPartial i (R i) x = 0
  mean : ∀ i, (∫ x, lift (R i) x ∂torusVolume 2) = 0

theorem Correction.solenoidal (h : Correction R) :
    DivergenceFreeKernel (functionKernel (fun i => lift (R i))) := by
  intro φ hφ
  have he (i : Fin 2) := lift_partial (h.regular i) i (h.normal i) φ hφ
  have hi (i : Fin 2) (_ : i ∈ Finset.univ) := hφ.integrable_mul_right
    (lift_integrable (lift_partial_continuous (h.regular i) i))
  simp only [kernelDiv, functionKernel, ← Finset.sum_neg_distrib, ← he]
  rw [← integral_finset_sum _ hi]
  refine (integral_congr_ae (g := fun _ => (0 : ℝ)) (ae_of_all _ fun x => ?_)).trans
    (integral_zero _ _)
  simp only [lift, ← Finset.sum_mul, h.divergence _ (displacement_mem x), zero_mul]

theorem Correction.bound (h : Correction R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i x, |lift (R i) x| ≤ B := by
  let f := fun x => ∑ i, |R i x|
  have hc : Continuous f := continuous_finset_sum _ fun i _ => (h.regular i).continuous.abs
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := fun _ : Fin 2 => -(1 / 2 : ℝ))
    (b := fun _ => 1 / 2)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 0 B, le_max_left _ _, fun i x => ?_⟩
  have he : |lift (R i) x| ≤ f (displacement x) :=
    single_le_sum (f := fun j => |R j (displacement x)|) (fun _ _ => abs_nonneg _) (mem_univ i)
  exact he.trans ((le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans
    ((hB _ (displacement_mem x)).trans (le_max_right _ _))))

end JabinWang.Vortex
