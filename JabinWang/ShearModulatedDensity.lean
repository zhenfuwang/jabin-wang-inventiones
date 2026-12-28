import JabinWang.ShearModulation

/-!
# Entropy and the first longitudinal Fourier coefficient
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

def modulated (u : Cell m → ℝ) (x : Cell (m+1)) := u (transverse x) * modulation x

theorem modulated_measurable (hu : Measurable u) : Measurable (modulated u) :=
  (hu.comp (transverse_preserving m).measurable).mul (modulation_test m).1.continuous.measurable

theorem modulated_nonneg (hu : ∀ y, 0 ≤ u y) (x : Cell (m+1)) : 0 ≤ modulated u x :=
  mul_nonneg (hu _) (modulation_pos x).le

theorem modulated_finite (hu : Measurable u) (hf : FiniteEntropyDensity (torusVolume m) u) :
    FiniteEntropyDensity (torusVolume (m+1)) (modulated u) := by
  refine ⟨?_,(transverse_modulation hu hf.integrable).trans hf.mass,?_⟩
  · filter_upwards [(transverse_preserving m).quasiMeasurePreserving.ae hf.nonneg] with x hx
    exact mul_nonneg hx (modulation_pos x).le
  have hi := (modulation_test m).integrable_mul_right
    ((transverse_preserving m).integrable_comp_of_integrable hf.finite)
  have hj := (modulation_log m).integrable_mul_right
    ((transverse_preserving m).integrable_comp_of_integrable hf.integrable)
  refine (hi.add hj).congr (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply,Function.comp_apply,modulated]
  by_cases hx : u (transverse x) = 0
  · simp [hx]
  rw [log_mul hx (modulation_pos x).ne']
  ring

theorem transverse_square (hu : Measurable u) (hf : FiniteEntropyDensity (torusVolume m) u) :
    (∫ x, (u (transverse x) * cosine 0 x) * cosine 0 x ∂torusVolume (m+1)) = 1 / 2 := by
  have hp : PeriodicTest (fun x : Cell (m+1) => sine 0 x * cosine 0 x) :=
    ⟨(sine_test 0).1.mul (cosine_test 0).1,fun z x => by
      simp only [(sine_test 0).2 z x,(cosine_test 0).2 z x]⟩
  have hi : Integrable (fun x => u (transverse x)) (torusVolume (m+1)) :=
    (transverse_preserving m).integrable_comp_of_integrable hf.integrable
  have hj := (cosine_test 0).integrable_mul_right ((cosine_test 0).integrable_mul_right hi)
  have he := (action hf.integrable hp).2
  have hh (x : Cell (m+1)) : u (transverse x) * cellPartial 0
      (fun y => sine 0 y * cosine 0 y) x =
      k * (2 * (u (transverse x) * cosine 0 x * cosine 0 x) - u (transverse x)) := by
    rw [cosine_primitive]
    ring
  simp_rw [hh] at he
  have hm : (∫ x, u (transverse x) ∂torusVolume (m+1)) = 1 :=
    (integral_preserving (transverse_preserving m) hu).trans hf.mass
  rw [integral_const_mul,integral_sub (hj.const_mul _) hi,integral_const_mul,hm] at he
  linarith only [(mul_eq_zero.mp he).resolve_left k_pos.ne']

theorem modulated_cosine (hu : Measurable u) (hf : FiniteEntropyDensity (torusVolume m) u) :
    (∫ x, modulated u x * cosine 0 x ∂torusVolume (m+1)) = 1 / 4 := by
  have hi : Integrable (fun x => u (transverse x)) (torusVolume (m+1)) :=
    (transverse_preserving m).integrable_comp_of_integrable hf.integrable
  have hj := (cosine_test 0).integrable_mul_right hi
  have he (x : Cell (m+1)) : modulated u x * cosine 0 x =
      u (transverse x) * cosine 0 x + u (transverse x) * cosine 0 x * cosine 0 x / 2 := by
    rw [modulated,modulation]
    ring
  simp_rw [he]
  rw [integral_add hj (((cosine_test 0).integrable_mul_right hj).div_const _),
    integral_div,transverse_cosine hf.integrable,transverse_square hu hf]
  norm_num

end

end Shear

end JabinWang
