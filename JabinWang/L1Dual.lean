import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Bounded representatives of functionals on L¹

On a probability space, restrict the functional to L² and use the
Hilbert space representation theorem. Testing the resulting density
on indicators gives the essential bound with the original operator
norm. This is sufficient for all smooth tests on the torus.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

private noncomputable def inclusion (μ : Measure X) [IsProbabilityMeasure μ] :
    Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 1 μ where
  toFun f := ((Lp.memLp f).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp f
  map_add' f g := by
    apply Lp.ext
    refine (MemLp.coeFn_toLp _).trans ((Lp.coeFn_add f g).trans ?_)
    exact ((MemLp.coeFn_toLp _).add (MemLp.coeFn_toLp _)).symm.trans (Lp.coeFn_add _ _).symm
  map_smul' a f := by
    apply Lp.ext
    refine (MemLp.coeFn_toLp _).trans ((Lp.coeFn_smul a f).trans ?_)
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
    filter_upwards [((Lp.memLp f).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).coeFn_toLp] with x hx
    simp only [Pi.smul_apply, hx, RingHom.id_apply]

noncomputable def l2ToL1 (μ : Measure X) [IsProbabilityMeasure μ] :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 1 μ :=
  (inclusion μ).mkContinuous 1 (by
    intro f
    change ‖(MemLp.mono_exponent (Lp.memLp f) (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp f‖ ≤ _
    rw [Lp.norm_toLp, one_mul, Lp.norm_def]
    apply ENNReal.toReal_mono (Lp.memLp f).2.ne
    simpa using eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) (Lp.memLp f).1)

theorem l2ToL1_ae (f : Lp ℝ 2 μ) : l2ToL1 μ f =ᵐ[μ] f :=
  ((Lp.memLp f).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).coeFn_toLp

theorem l2ToL1_indicator {s : Set X} (hs : MeasurableSet s) (h : μ s ≠ ∞) :
    l2ToL1 μ (indicatorConstLp 2 hs h (1 : ℝ)) = indicatorConstLp 1 hs h (1 : ℝ) := by
  apply Lp.ext
  exact (l2ToL1_ae _).trans (indicatorConstLp_coeFn.trans
    indicatorConstLp_coeFn.symm)

theorem l1_dual_on_l2 (F : Lp ℝ 1 μ →L[ℝ] ℝ) :
    ∃ v : X → ℝ, MemLp v ∞ μ ∧ (∀ᵐ x ∂μ, |v x| ≤ ‖F‖) ∧
      ∀ (f : X → ℝ) (_hf : MemLp f 2 μ) (hi : MemLp f 1 μ),
        F (hi.toLp f) = ∫ x, v x * f x ∂μ := by
  let v := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm (F.comp (l2ToL1 μ))
  have he (g : Lp ℝ 2 μ) : ⟪v, g⟫ = F (l2ToL1 μ g) :=
    InnerProductSpace.toDual_symm_apply
  have hset (s : Set X) (hs : MeasurableSet s) (h : μ s < ∞) :
      |∫ x in s, v x ∂μ| ≤ ‖F‖ * μ.real s := by
    rw [← L2.inner_indicatorConstLp_one hs h.ne v, real_inner_comm, he, l2ToL1_indicator,
      ← Real.norm_eq_abs]
    simpa [norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top] using
      F.le_opNorm (indicatorConstLp 1 hs h.ne (1 : ℝ))
  have hi := (Lp.memLp v).integrable (by norm_num)
  have hu : (v : X → ℝ) ≤ᵐ[μ] fun _ => ‖F‖ := by
    refine ae_le_of_forall_setIntegral_le hi (integrable_const _) fun s hs h => ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm]
    exact (le_abs_self _).trans (hset s hs h)
  have hl : (fun _ => -‖F‖) ≤ᵐ[μ] (v : X → ℝ) := by
    refine ae_le_of_forall_setIntegral_le (integrable_const _) hi fun s hs h => ?_
    rw [setIntegral_const, smul_eq_mul, mul_neg, mul_comm]
    exact (abs_le.mp (hset s hs h)).1
  have hb : ∀ᵐ x ∂μ, |v x| ≤ ‖F‖ := (hl.and hu).mono fun _ hx => abs_le.mpr hx
  refine ⟨v, MemLp.of_bound hi.aestronglyMeasurable ‖F‖ hb, hb, fun f hf hi => ?_⟩
  have hh : l2ToL1 μ (hf.toLp f) = hi.toLp f :=
    Lp.ext ((l2ToL1_ae _).trans (hf.coeFn_toLp.trans hi.coeFn_toLp.symm))
  rw [← hh, ← he, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  simp [hx, mul_comm]

end JabinWang
