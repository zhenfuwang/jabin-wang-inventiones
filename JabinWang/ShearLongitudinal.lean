import JabinWang.ShearModulatedDensity

/-!
# A nonzero longitudinal coefficient rules out a uniform complement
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

theorem labelled_cosine (hu : Measurable u) (hf : FiniteEntropyDensity (torusVolume m) u)
    (i : Fin N) :
    (∫ x, randomLabel N (modulated u) x * cosine 0 (x i) ∂base N m) = (1 / 4 : ℝ) / N := by
  have hi := (modulated_finite hu hf).integrable
  have hc := cosine_test (0 : Fin (m+1))
  have hj : Integrable (cosine 0) (torusVolume (m+1)) := by
    simpa using hc.integrable_mul_right (integrable_const (1 : ℝ))
  have he := (randomLabel_pairing (modulated_measurable hu) hi hc.1.continuous.measurable hj
    (hc.integrable_mul_right hi) i).2
  simpa only [modulated_cosine hu hf,cosine_mean,mul_zero,add_zero] using he

theorem lifted_cosine (h : Lifted p) (i : Fin N) :
    (∫ x, p x * cosine 0 (x i) ∂base N m) = 0 := by
  have hh : (0 : Fin (m+1)) ∉ range (Fin.succEmb m) := by
    rintro ⟨j,hj⟩
    exact Fin.succ_ne_zero j hj
  let φ : State N m → ℝ := fun x => sine 0 (x i)
  have hφ : JointPeriodicTest φ := by
    refine ⟨(sine_test 0).1.comp (contDiff_apply ℝ (Cell (m+1)) i),?_,1,fun x => sine_bound _ _⟩
    intro z x
    exact (sine_test 0).2 (z i) (x i)
  have he (x : State N m) : jointPartial i 0 φ x = k * cosine 0 (x i) := by
    have hx := joint_update_partial hφ x i 0 (x i)
    rw [Function.update_eq_self] at hx
    simp only [φ,Function.update_self] at hx
    rw [← hx,sine_partial,if_pos rfl]
  have hz := PeriodicFlow.UniformComplement.flat h hh i φ hφ
  simp only [he,mul_left_comm _ k,integral_const_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left k_pos.ne'

theorem modulated_not_lifted (hN : 0 < N) (hu : Measurable u)
    (hf : FiniteEntropyDensity (torusVolume m) u) :
    ¬ Lifted (randomLabel N (modulated u)) := by
  intro h
  let i : Fin N := ⟨0,hN⟩
  have he := lifted_cosine h i
  rw [labelled_cosine hu hf] at he
  exact (by positivity : 0 < (1 / 4 : ℝ) / N).ne' he

end

end Shear

end JabinWang
