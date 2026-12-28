import JabinWang.FormApproximation
import JabinWang.ExistenceFieldCut

/-!
# Form approximation at strong critical integrability
-/

namespace JabinWang

open MeasureTheory Real Filter Set
open scoped ENNReal Topology ContDiff

variable {d : ℕ} {k g f φ : Cell d → ℝ} {p r A B C ε : ℝ}

open Existence

theorem FormApproximation.dominated {u : ℕ → Cell d → ℝ}
    (hd : 1 < d) (hr : 1 < r) (hle : (d:ℝ)/2 ≤ r)
    (hm : ∀ n, Measurable (fun x => u n x - k x))
    {D : Cell d → ℝ} (hi : Integrable D (torusVolume d))
    (hb : ∀ n, ∀ᵐ x ∂torusVolume d, ‖u n x - k x‖ ^ r ≤ D x)
    (ht : ∀ᵐ x ∂torusVolume d, Tendsto (fun n => u n x) atTop (𝓝 (k x))) :
    FormApproximation u k := by
  have hx (n) := ((hm n).norm.pow_const r).aestronglyMeasurable (μ := torusVolume d)
  have hu (n) : ∀ᵐ x ∂torusVolume d, ‖‖u n x - k x‖ ^ r‖ ≤ D x :=
    (hb n).mono fun _ h => (Real.norm_of_nonneg (rpow_nonneg (norm_nonneg _) _)).trans_le h
  refine of_moments hd hr hle hm (fun n => hi.mono' (hx n) (hu n)) ?_
  have hr' := zero_lt_one.trans hr
  have hv : ∀ᵐ x ∂torusVolume d, Tendsto (fun n => ‖u n x - k x‖ ^ r) atTop (𝓝 0) := by
    filter_upwards [ht] with x hh
    simpa only [sub_self,norm_zero,Real.zero_rpow hr'.ne'] using
      ((hh.sub_const (k x)).norm.rpow_const (p := r) (Or.inr hr'.le))
  simpa only [integral_zero] using
    tendsto_integral_of_dominated_convergence D hx hi hu hv

theorem FormApproximable.of_memLp (hd : 1 < d) (hr : 1 < r) (hle : (d:ℝ)/2 ≤ r)
    (hm : Measurable k) (hp : ∀ a : Fin d → ℤ, Function.Periodic k (fun i => (a i : ℝ)))
    (hi : MemLp k (ENNReal.ofReal r) (torusVolume d)) :
    FormApproximable k := by
  have hr' := zero_lt_one.trans hr
  have hx := (integrable_norm_rpow_iff hi.1 (ENNReal.ofReal_pos.mpr hr').ne'
    ENNReal.ofReal_ne_top).mpr hi
  rw [ENNReal.toReal_ofReal hr'.le] at hx
  have ht : FormApproximation (truncate k) k := by
    refine FormApproximation.dominated hd hr hle (fun n => (truncate_measurable hm n).sub hm) hx
      (fun n => ae_of_all _ fun y => ?_) (ae_of_all _ fun y => ?_)
    · apply Real.rpow_le_rpow (norm_nonneg _) _ hr'.le
      unfold truncate
      split <;> simp
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop ‖k y‖)] with n hn
    simp only [truncate,if_pos hn]
  intro ε hε
  obtain ⟨n,hn⟩ := (ht ε hε).exists
  exact ⟨_,truncate_measurable hm n,fun a x => by simp only [truncate,hp a x],
    ⟨_,truncate_bound k n⟩,hn.swap⟩

end JabinWang
