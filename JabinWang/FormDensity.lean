import JabinWang.FormBound

/-!
# Testing a form bound on nonnegative densities including the vacuum
-/

namespace JabinWang

open MeasureTheory Real Set Filter Finset EnergyTest
open scoped ENNReal Topology ContDiff

variable {d : ℕ} {φ k g : Cell d → ℝ} {p q a b A B C : ℝ}

namespace FormBound

variable {u : Cell d → ℝ} {v : Fin d → Cell d → ℝ}

theorem root_bound (hu : PeriodicTest u) (hp : ∀ x, 0 < u x)
    (hv : ∀ j, Integrable (v j) (torusVolume d))
    (hw : ∀ j x, cellPartial j u x ^ 2 ≤ u x * v j x) :
    cost (fun x => √(u x)) ≤ (∫ x, u x ∂torusVolume d) +
      ∑ j, (∫ x, v j x ∂torusVolume d) / 4 := by
  have ht : PeriodicTest (fun x => √(u x)) :=
    ⟨hu.1.sqrt (fun x => (hp x).ne'),fun z x => congrArg Real.sqrt (hu.2 z x)⟩
  rw [cost_eq ht]
  refine add_le_add (integral_congr_ae (ae_of_all _ fun x => Real.sq_sqrt (hp x).le)).le
    (sum_le_sum fun j _ => ?_)
  rw [← integral_div]
  refine integral_mono (square_test (ht.partial j)).integrable ((hv j).div_const _) fun x => ?_
  have he : cellPartial j (fun y => √(u y)) x =
      1 / (2 * √(u x)) * cellPartial j u x :=
    DFunLike.congr_fun (((hu.1.differentiable (by simp) x).hasFDerivAt.sqrt
      (hp x).ne').fderiv) _
  change _ ≤ v j x / 4
  rw [he,mul_pow,div_pow,mul_pow,Real.sq_sqrt (hp x).le,one_pow]
  have h := hp x
  field_simp
  nlinarith [hw j x]

theorem density (h : FormBound k C) (hu : PeriodicTest u) (hp : ∀ x, 0 ≤ u x)
    (hv : ∀ j, Integrable (v j) (torusVolume d)) (hn : ∀ j x, 0 ≤ v j x)
    (hw : ∀ j x, cellPartial j u x ^ 2 ≤ u x * v j x) :
    (∫ x, |k x| * u x ∂torusVolume d) ≤
      C * ((∫ x, u x ∂torusVolume d) + ∑ j, (∫ x, v j x ∂torusVolume d) / 4) := by
  let F := fun δ : ℝ => C * (((∫ x, u x ∂torusVolume d) + δ) +
    ∑ j, (∫ x, v j x ∂torusVolume d) / 4)
  have ht : Continuous F := by unfold F; fun_prop
  have hl : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := ht.continuousWithinAt
  simp only [F,add_zero] at hl
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ' : 0 < δ := hδ
  let w := fun x => u x + δ
  have hpos (x) : 0 < w x := add_pos_of_nonneg_of_pos (hp x) hδ'
  have hm : PeriodicTest w :=
    ⟨hu.1.add contDiff_const,fun z x => congrArg (· + δ) (hu.2 z x)⟩
  have hs : PeriodicTest (fun x => √(w x)) :=
    ⟨hm.1.sqrt (fun x => (hpos x).ne'),fun z x => congrArg Real.sqrt (hm.2 z x)⟩
  have hv' := root_bound hm hpos hv (fun j x => by
    have he : cellPartial j w x = cellPartial j u x := by
      unfold cellPartial w
      rw [fderiv_add_const]
    rw [he]
    exact (hw j x).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hδ'.le) (hn j x)))
  have hb := (h.test _ hs).trans (mul_le_mul_of_nonneg_left hv' h.nonneg)
  simp only [Real.sq_sqrt (hpos _).le] at hb
  have he : (∫ x, w x ∂torusVolume d) = (∫ x, u x ∂torusVolume d) + δ := by
    simp [w,integral_add hu.integrable (integrable_const δ)]
  rw [he] at hb
  exact (integral_mono (hu.integrable_mul_right h.integrable.abs)
    (hm.integrable_mul_right h.integrable.abs) fun x => mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right hδ'.le) (abs_nonneg _)).trans hb

end FormBound

end JabinWang
