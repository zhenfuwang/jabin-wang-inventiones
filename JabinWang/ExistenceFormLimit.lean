import JabinWang.ExistenceFormControl
import JabinWang.ExistenceVaryingLimit
import JabinWang.FormApproximation

/-!
# Strong convergence of the external current in weak equations
-/

namespace JabinWang
noncomputable section

namespace Existence

open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace ContDiff

variable {N d : ℕ} {T K C ε : ℝ} {U : Ultrafilter ℕ} {v : Population N d T}
  {q : ℕ → Population N d T} {b g : SpaceTime N d → ℝ}

theorem FormControl.action (h : FormControl v K) (hb : MemLp b ⊤ (region N d T))
    {B : ℝ} (hB : 0 ≤ B) (hh : ∀ᵐ z ∂region N d T, ‖b z‖ ≤ B)
    {k : Cell d → ℝ} (hk : FormBound k C) (hm : Measurable k)
    (hp : ∀ a : Fin d → ℤ, Function.Periodic k (fun j => (a j : ℝ))) (i : Fin N) :
    Integrable (fun z => k (z.2 i) * b z) (law v T) ∧
      (∫ z, ‖k (z.2 i) * b z‖ ∂law v T) ≤ C * |K| * B := by
  obtain ⟨hi,hc⟩ := h hk hm hp i
  have hu : Integrable (fun z => k (z.2 i) * b z) (law v T) :=
    hi.mul_of_top_left (top_law v hb)
  refine ⟨hu,le_trans ?_ (mul_le_mul_of_nonneg_right
    (hc.trans (mul_le_mul_of_nonneg_left (le_abs_self K) hk.nonneg)) hB)⟩
  rw [← integral_mul_const]
  refine integral_mono_ae hu.norm (hi.abs.mul_const B) ?_
  filter_upwards [(law_absolutelyContinuous v).ae_le hh] with z hz
  rw [norm_mul,Real.norm_eq_abs (k _)]
  exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)

/-- The test factor can depend on the full configuration. No marginal
or projection identity is used in this passage to the limit. -/
theorem PopulationLimit.form_varying {u : ℕ → Cell d → ℝ} {k : Cell d → ℝ}
    (hl : PopulationLimit U q v) (hU : (U : Filter ℕ) ≤ atTop)
    (hc : ∀ n, FormControl (q n) K)
    (hb : MovingConfiguration b) (i : Fin N)
    (ha : FormApproximation u k) (hu : ∀ n, MemLp (u n) ⊤ (torusVolume d))
    (hm : ∀ n, Measurable (fun x => u n x - k x))
    (hp : ∀ n, ∀ a : Fin d → ℤ,
      Function.Periodic (fun x => u n x - k x) (fun j => (a j : ℝ))) :
    Integrable (fun z => k (z.2 i) * b z) (law v T) ∧
    Tendsto (fun n => ∫ z, u n (z.2 i) * b z ∂law (q n) T) U
      (𝓝 (∫ z, k (z.2 i) * b z ∂law v T)) := by
  have ht := moving_top T hb
  refine hl.varying (u := fun n z => u n (z.2 i) * b z)
    hU (fun n => ht.mul' (lift_top (hu n) i)) ?_ ?_
  · intro n
    simp only [← sub_mul]
    exact ((hm n).comp ((measurable_pi_apply i).comp measurable_snd)).mul
      hb.smooth.continuous.measurable
  obtain ⟨B,hB⟩ := measurable_bound ht
  have hB' : ∀ᵐ z ∂region N d T, ‖b z‖ ≤ |B| :=
    hB.mono fun _ h => h.trans (le_abs_self B)
  intro ε hε
  let D := |K| * |B| + 1
  have hD : 0 < D := by unfold D; positivity
  have hδ := div_pos hε hD
  filter_upwards [ha _ hδ] with n hn
  intro j
  simp only [← sub_mul]
  obtain ⟨hi,hj⟩ := FormControl.action (hc j) ht (abs_nonneg _) hB' hn (hm n) (hp n) i
  refine ⟨hi,hj.trans ?_⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    hδ.le).trans_eq (div_mul_cancel₀ ε hD.ne')

end Existence

end

end JabinWang
