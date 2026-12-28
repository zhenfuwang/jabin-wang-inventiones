import JabinWang.ShearPowerCriterion
import JabinWang.ShearTheorem1

/-!
# A longitudinal modulation preserving the transverse marginal
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {T σ θ : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {g : Cell m → ℝ}
  {κ : KernelDistribution (m+1)}
  {p : State N m → ℝ} {ρ : ℝ → State N m → ℝ} {w : Fin N → Slab N m → E}

open Real Waves

variable {a b : ℝ} {u : Cell m → ℝ}

def modulation (x : Cell (m+1)) := 1 + cosine 0 x / 2

theorem modulation_test (m : ℕ) : PeriodicTest (modulation (m := m)) :=
  ⟨contDiff_const.add ((cosine_test 0).1.div_const _),fun z x => by
    simp only [modulation,(cosine_test 0).2 z x]⟩

theorem modulation_pos (x : Cell (m+1)) : 0 < modulation x := by
  have h := (abs_le.mp (cosine_bound 0 x)).1
  unfold modulation
  linarith

theorem modulation_log (m : ℕ) :
    PeriodicTest (fun x : Cell (m+1) => modulation x * log (modulation x)) := by
  have h := modulation_test m
  exact ⟨h.1.mul (h.1.log fun x => (modulation_pos x).ne'),
    fun z x => by simp only [h.2 z x]⟩

theorem transverse_cosine (hi : Integrable u (torusVolume m)) :
    (∫ x, u (transverse x) * cosine 0 x ∂torusVolume (m+1)) = 0 := by
  have he := (action hi (sine_test 0)).2
  simp only [sine_partial,if_pos,mul_left_comm _ k,integral_const_mul] at he
  exact (mul_eq_zero.mp he).resolve_left k_pos.ne'

theorem transverse_modulation (hu : Measurable u) (hi : Integrable u (torusVolume m)) :
    (∫ x, u (transverse x) * modulation x ∂torusVolume (m+1)) = ∫ y, u y ∂torusVolume m := by
  have hf : Integrable (fun x => u (transverse x)) (torusVolume (m+1)) :=
    (transverse_preserving m).integrable_comp_of_integrable hi
  have hh := (cosine_test 0).integrable_mul_right hf
  simp only [modulation,mul_add,mul_one,← mul_div_assoc]
  rw [integral_add hf (hh.div_const _),integral_div,transverse_cosine hi,zero_div,add_zero]
  exact integral_preserving (transverse_preserving m) hu

theorem cosine_primitive (x : Cell (m+1)) :
    cellPartial 0 (fun y => sine 0 y * cosine 0 y) x =
      k * (2 * (cosine 0 x * cosine 0 x) - 1) := by
  have h := unit 0 x
  have he : cellPartial 0 (fun y => sine 0 y * cosine 0 y) x =
      cellPartial 0 (sine 0) x * cosine 0 x + sine 0 x * cellPartial 0 (cosine 0) x := by
    simp only [cellPartial,fderiv_fun_mul ((sine_test 0).1.differentiable (by simp) x)
      ((cosine_test 0).1.differentiable (by simp) x)]
    simp [mul_comm,add_comm]
  simp only [he,sine_partial,cosine_partial,if_pos]
  linear_combination -k * h

end

end Shear

end JabinWang
