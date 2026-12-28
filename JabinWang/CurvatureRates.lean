import JabinWang.TimeCurvature
import JabinWang.TorusReferenceData

/-!
# Comparing the componentwise and Frobenius Hessian rates
-/

namespace JabinWang

open MeasureTheory Filter FirstOrder
open Finset
open scoped RealInnerProductSpace ENNReal Topology

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {u w : Fin N → ℝ × (Fin N → Cell d) → E}
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {i l : Fin N}
  {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ}
  {U L : Fin d → Cell d → ℝ} {K B G c M β s T : ℝ}
  {b ψ r : Cell d → ℝ} {g : Fin d → Cell d → ℝ}
  {D : InteractionFields (Cell d) d} {f : Cell d → ℝ} {A C J : ℝ}
  {μ : Measure (ℝ × (Fin N → Cell d))} [IsProbabilityMeasure μ]

open Set (Icc)
variable {v p : ℝ → Cell d → ℝ} {F : Cell d → E} {σ τ R H : ℝ}

theorem hessianLength_le_sum (H : Fin (d*d) → Cell d → ℝ) (x : Cell d) :
    hessianLength H x ≤ ∑ k, |H k x| := by
  refine le_of_sq_le_sq ?_ (sum_nonneg fun _ _ => abs_nonneg _)
  rw [hessianLength_sq,sq,Finset.sum_mul]
  refine sum_le_sum fun k _ => ?_
  rw [← sq_abs,sq]
  exact mul_le_mul_of_nonneg_left (single_le_sum
    (f := fun i => |H i x|) (fun _ _ => abs_nonneg _) (mem_univ k)) (abs_nonneg _)

theorem densityHessianSize_le_rate (v : ℝ → Cell d → ℝ) (T : ℝ) :
    densityHessianSize v T ≤ curvatureRate v T := by
  unfold densityHessianSize hessianSize curvatureRate timeLpRate
  refine iSup_le fun p => iSup_le fun k => le_iSup_of_le p ?_
  refine ENNReal.div_le_div_right (essSup_mono_ae (ae_of_all _ fun s => ?_)) _
  apply eLpNorm_mono
  intro x
  exact (hessianLength_entry (canonicalHess v s) k x).trans (le_abs_self _)

/-- Taking the Euclidean length inside each spatial norm does not
require stronger growth hypotheses than taking all entries separately. -/
theorem curvatureRate_of_slope (hA : 0 ≤ A)
    (ha : HessianSlope (kernelFields 0 0 (canonicalGrad v) (canonicalHess v)) T A) :
    curvatureRate v T ≤ ENNReal.ofReal ((d*d : ℕ) * A) := by
  refine timeLpRate_le_iff.mpr fun p hp => ?_
  filter_upwards [ha p hp] with s hs
  have h₁ : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  let a := fun k x => |canonicalHess v s k x|
  have hm (k) : MemLp (a k) (ENNReal.ofReal p) (torusVolume d) := (hs k).1.norm
  refine le_trans (b := eLpNorm (∑ k, a k) (ENNReal.ofReal p) (torusVolume d)) ?_ ?_
  · apply eLpNorm_mono
    intro x
    have hx : 0 ≤ hessianLength (canonicalHess v s) x := Real.sqrt_nonneg _
    rw [Real.norm_eq_abs,abs_of_nonneg hx,Finset.sum_apply]
    exact (hessianLength_le_sum _ _).trans (Real.le_norm_self _)
  refine (eLpNorm_sum_le (fun k _ => (hm k).1) h₁).trans ?_
  have hh : 0 ≤ p * A := mul_nonneg (zero_le_one.trans hp) hA
  refine le_trans (b := ∑ _k : Fin (d*d), ENNReal.ofReal (p * A)) ?_ ?_
  · refine sum_le_sum fun k _ => ?_
    rw [ENNReal.le_ofReal_iff_toReal_le (hm k).eLpNorm_ne_top hh]
    change (eLpNorm (fun x => ‖canonicalHess v s k x‖) _ _).toReal ≤ _
    rw [eLpNorm_norm]
    exact (hs k).2
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hh),sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_left_comm]

theorem curvatureRate_finite_iff (hm : Measurable (Function.uncurry v)) :
    curvatureRate v T ≠ ⊤ ↔ densityHessianSize v T ≠ ⊤ := by
  refine ⟨fun h => ne_top_of_le_ne_top h (densityHessianSize_le_rate v T),fun h => ?_⟩
  have hs := hessianSlope_of_size (P := kernelFields 0 0 (canonicalGrad v) (canonicalHess v))
    (canonicalHess_measurable hm) h
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (curvatureRate_of_slope ENNReal.toReal_nonneg hs)
end JabinWang
