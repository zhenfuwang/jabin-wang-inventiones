import JabinWang.TaylorGreenParticles
import JabinWang.VortexVanishingViscosity

/-!
# A compact family of references for arbitrary nonnegative Taylor–Green viscosities
-/

namespace JabinWang
namespace TaylorGreen

open MeasureTheory Set Filter Fluid SquareGreen
open Waves (k k_pos)
open scoped ContDiff Topology

noncomputable section

variable {σ T t : ℝ}


open Inviscid

variable {N : ℕ} {τ a : ℝ} {ρ : ℝ → (Fin N → Cell 2) → ℝ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {e : Fin 2 → E}

/-- A unit interval of amplitudes contains every time slice of every
nonnegative-viscosity Taylor–Green density. -/
def mixture (a : ℝ) (x : Cell 2) := a * (density 0 0 x - 1) + 1

theorem mixture_reference : SmoothReference mixture 1 (1/2) := by
  have hi := integrable_of_integral_eq_one (mass 0 0)
  have h := (density_smooth 0).slice 0
  refine ⟨(contDiff_fst.mul ((h.1.comp contDiff_snd).sub contDiff_const)).add contDiff_const,
    fun a b x => ?_, fun a ha x => ?_, fun a _ => ?_⟩
  · change a * (density 0 0 _ - 1) + 1 = a * (density 0 0 x - 1) + 1
    rw [show density 0 0 (x + _) = density 0 0 x from h.2 b x]
  · have hl := (bounds (σ := 0) (t := 0) le_rfl le_rfl x).1
    unfold mixture
    nlinarith [ha.1, ha.2]
  unfold mixture
  rw [integral_add ((hi.sub' (integrable_const 1)).const_mul _) (integrable_const _),
    integral_const_mul, integral_sub hi (integrable_const _)]
  simp [mass]

theorem density_mixture (σ t : ℝ) :
    density σ t = mixture (Real.exp ((-2 * k ^ 2 * σ) * t)) := by
  funext x
  rw [mixture, initial, density_eq, amplitude]
  dsimp only
  ring

theorem mixture_mem (hσ : 0 ≤ σ) (ht : 0 ≤ t) :
    Real.exp ((-2 * k ^ 2 * σ) * t) ∈ Icc (0 : ℝ) 1 :=
  ⟨(Real.exp_pos _).le, amplitude_le_one (z := (t,0)) hσ ht⟩

/-- Spatial estimates are independent of both viscosity and time. -/
theorem uniform_controls :
    ∃ B J M : ℝ, 0 ≤ B ∧ 0 ≤ J ∧ 0 ≤ M ∧ ∀ σ : ℝ, 0 ≤ σ → ∀ t : ℝ, 0 ≤ t →
      W1Slice (density σ t) B B ∧ W1Slice (fun x => Real.log (density σ t x)) J J ∧
        LogHessianSlice (density σ t) M := by
  have h := mixture_reference
  have ht : Inviscid.Test (Function.uncurry mixture) :=
    ⟨h.smooth, fun b z => by
      simp only [Function.uncurry, Prod.fst_add, Prod.snd_add, add_zero, h.periodic z.1 b z.2]⟩
  obtain ⟨B,hB,hb⟩ := ht.uniform_slice 1
  obtain ⟨J,M,hJ,hM,hh⟩ := h.log_controls (by norm_num)
  refine ⟨B,J,M,hB,hJ,hM,fun σ hσ t ht => ?_⟩
  rw [density_mixture]
  exact ⟨hb _ (mixture_mem hσ ht),hh _ (mixture_mem hσ ht)⟩

private theorem exp_gap {x y : ℝ} (hx : x ≤ 0) :
    Real.exp x - Real.exp y ≤ |x - y| := by
  have hb := Real.add_one_le_exp (y - x)
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos x)] at hb
  calc
    _ ≤ (x - y) * Real.exp x := by linarith
    _ ≤ |x - y| * Real.exp x := mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos x).le
    _ ≤ |x - y| := mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr hx)

theorem density_gap (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (ht : t ∈ Icc 0 T) (x : Cell 2) :
    |density τ t x - density σ t x| ≤ k ^ 2 * T * |σ - τ| := by
  have hm (s : ℝ) (hs : 0 ≤ s) : -2 * k ^ 2 * s * t ≤ 0 :=
    Real.exp_le_one_iff.mp (mixture_mem hs ht.1).2
  have hg : |Real.exp (-2 * k ^ 2 * τ * t) - Real.exp (-2 * k ^ 2 * σ * t)| ≤
      |(-2 * k ^ 2 * τ * t) - (-2 * k ^ 2 * σ * t)| := by
    rw [abs_le, neg_le, neg_sub]
    exact ⟨by rw [abs_sub_comm]; exact exp_gap (hm σ hσ), exp_gap (hm τ hτ)⟩
  rw [show -2 * k ^ 2 * τ * t - -2 * k ^ 2 * σ * t =
    2 * k ^ 2 * t * (σ - τ) by ring, abs_mul, abs_of_nonneg
    (mul_nonneg (by positivity) ht.1)] at hg
  have hb : |density 0 0 x - 1| ≤ 1/2 := by
    obtain ⟨hl,hu⟩ := bounds (σ := 0) (t := 0) le_rfl le_rfl x
    rw [abs_le]
    constructor <;> linarith
  rw [density_mixture, density_mixture, mixture, mixture, add_sub_add_right_eq_sub,
    ← sub_mul, abs_mul]
  refine (mul_le_mul hg hb (abs_nonneg _) ((abs_nonneg _).trans hg)).trans ?_
  have hu := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht.2 (sq_nonneg k)) (abs_nonneg (σ - τ))
  linarith

end

end TaylorGreen

end JabinWang
