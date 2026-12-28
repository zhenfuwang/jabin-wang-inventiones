import JabinWang.MomentConstraint
import JabinWang.ExistenceFieldCut

/-!
# Passing from normalized bounded tests to arbitrary quadratic potentials
-/

namespace JabinWang
namespace Existence

open MeasureTheory Real Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

noncomputable section

variable {R p q w r t a b C : ℝ}

variable {N d : ℕ} {T s δ : ℝ} {v : Population N d T}

namespace MomentControl

variable {P : Initial N d} {k : Cell d → ℝ}

theorem bounded (h : MomentControl P δ v) (hδ : 0 < δ) (hR : 1 ≤ R) (hC : 0 < C)
    (hk : FormBound k C) (hb : MemLp k ⊤ (torusVolume d)) (i : Fin N) :
    (∫ z, |k (z.2 i)| ∂law v T) ≤
      R * T * (∫ x, |k x| ∂torusVolume d) + C * (P.shifted R / δ) := by
  have hinv := inv_pos.mpr hC
  have hk' := hk.const_mul C⁻¹
  rw [abs_of_pos hinv,inv_mul_cancel₀ hC.ne'] at hk'
  let u (x) := C⁻¹ * k x
  have hh : (∫ z, |u (z.2 i)| ∂law v T) ≤
      R * T * (∫ x, |u x| ∂torusVolume d) + P.shifted R / δ := by
    rw [integral_law,← sub_le_iff_le_add',le_div_iff₀ hδ,mul_comm _ δ]
    exact sub_nonpos.mp (h ⟨i,u,hb.const_mul C⁻¹,hk',R,hR⟩)
  simp only [u,abs_mul,abs_of_pos hinv,integral_const_mul] at hh
  have ht := mul_le_mul_of_nonneg_left hh hC.le
  rw [mul_inv_cancel_left₀ hC.ne',mul_add,mul_left_comm C (R*T),mul_inv_cancel_left₀ hC.ne'] at ht
  exact ht

/-- The estimate extends to unbounded measurable potentials by
truncation. No periodicity assumption is needed for these tests. -/
theorem estimate (h : MomentControl P δ v) (hδ : 0 < δ) (hT : 0 ≤ T)
    (hR : 1 ≤ R) (hC : 0 < C) (hk : FormBound k C) (hm : Measurable k) (i : Fin N) :
    Integrable (fun z => k (z.2 i)) (law v T) ∧
    (∫ z, |k (z.2 i)| ∂law v T) ≤
      R * T * (∫ x, |k x| ∂torusVolume d) + C * (P.shifted R / δ) := by
  let g := fun z : SpaceTime N d => k (z.2 i)
  let u := fun n (z : SpaceTime N d) => |truncate k n (z.2 i)|
  have hg : Measurable g := hm.comp ((measurable_pi_apply i).comp measurable_snd)
  have hu (n x) : |truncate k n x| ≤ |k x| := by
    unfold truncate
    split <;> simp
  have ht (n) : FormBound (truncate k n) C :=
    hk.mono (truncate_measurable hm n).aestronglyMeasurable (ae_of_all _ (hu n))
  have hi (n) : Integrable (u n) (law v T) :=
    (integrable_law_top v le_rfl (lift_top (truncate_top hm n _) i)).abs
  have hn (n) : 0 ≤ᵐ[law v T] u n := ae_of_all _ fun _ => abs_nonneg _
  have hl (z : SpaceTime N d) : Tendsto (fun n => u n z) atTop (𝓝 |g z|) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop ‖k (z.2 i)‖)] with n hzn
    simp only [u,truncate,if_pos hzn,g]
  have hs (n) : (∫ z, u n z ∂law v T) ≤
      R * T * (∫ x, |k x| ∂torusVolume d) + C * (P.shifted R / δ) :=
    (bounded h hδ hR hC (ht n) (truncate_top hm n _) i).trans
      (add_le_add (mul_le_mul_of_nonneg_left
        (integral_mono (ht n).integrable.abs hk.integrable.abs (hu n))
        (mul_nonneg (zero_le_one.trans hR) hT)) le_rfl)
  obtain ⟨hi',hs'⟩ := fatou_bound hi hn (continuous_abs.measurable.comp hg) (ae_of_all _ hl) hs
  exact ⟨(integrable_norm_iff hg.aestronglyMeasurable).mp hi',hs'⟩

end MomentControl

end

end Existence

end JabinWang
