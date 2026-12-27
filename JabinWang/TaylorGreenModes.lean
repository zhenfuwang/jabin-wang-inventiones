import JabinWang.FluidCalculus
import JabinWang.PeriodicWaves

/-!
# Separable modes and exponential decay for the Taylor–Green vortex
-/

namespace JabinWang
namespace TaylorGreen

open MeasureTheory Set Filter Fluid SquareGreen
open Waves (k k_pos)
open scoped ContDiff Topology

noncomputable section

variable {σ T t : ℝ}

def sine (i : Fin 2) : Scalar := fun z => Waves.sine i z.2

def cosine (i : Fin 2) : Scalar := fun z => Waves.cosine i z.2

def amplitude (σ : ℝ) : Scalar := fun z => Real.exp ((-2 * k ^ 2 * σ) * z.1)

theorem sine_smooth (i : Fin 2) : Smooth (sine i) :=
  ⟨(Waves.sine_test i).1.comp contDiff_snd, fun b z => (Waves.sine_test i).2 b z.2⟩

theorem cosine_smooth (i : Fin 2) : Smooth (cosine i) :=
  ⟨(Waves.cosine_test i).1.comp contDiff_snd, fun b z => (Waves.cosine_test i).2 b z.2⟩

theorem amplitude_smooth (σ : ℝ) : Smooth (amplitude σ) :=
  ⟨(contDiff_const.mul contDiff_fst).exp, fun _ _ => by simp [amplitude]⟩

theorem unit (i : Fin 2) (z : Point) : sine i z ^ 2 + cosine i z ^ 2 = 1 :=
  Waves.unit i z.2

theorem amplitude_pos (σ : ℝ) (z : Point) : 0 < amplitude σ z := Real.exp_pos _

theorem amplitude_le_one (hσ : 0 ≤ σ) {z : Point} (ht : 0 ≤ z.1) : amplitude σ z ≤ 1 := by
  rw [amplitude, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)) hσ) ht

theorem sine_space (i j : Fin 2) :
    D (spaceAxis j) (sine i) = if i = j then k • cosine i else 0 := by
  funext ⟨t,x⟩
  rw [← (sine_smooth i).space j t x]
  change cellPartial j (Waves.sine i) x = _
  rw [Waves.sine_partial]
  split <;> rfl

theorem cosine_space (i j : Fin 2) :
    D (spaceAxis j) (cosine i) = if i = j then (-k) • sine i else 0 := by
  funext ⟨t,x⟩
  rw [← (cosine_smooth i).space j t x]
  change cellPartial j (Waves.cosine i) x = _
  rw [Waves.cosine_partial]
  split <;> rfl

theorem amplitude_space (σ : ℝ) (j : Fin 2) : D (spaceAxis j) (amplitude σ) = 0 := by
  funext ⟨t,x⟩
  rw [← (amplitude_smooth σ).space j t x]
  simp [amplitude, cellPartial]

theorem sine_time (i : Fin 2) : D (1,0) (sine i) = 0 := by
  funext ⟨t,x⟩
  exact ((sine_smooth i).time t x).unique (hasDerivAt_const t (Waves.sine i x))

theorem cosine_time (i : Fin 2) : D (1,0) (cosine i) = 0 := by
  funext ⟨t,x⟩
  exact ((cosine_smooth i).time t x).unique (hasDerivAt_const t (Waves.cosine i x))

theorem amplitude_time (σ : ℝ) :
    D (1,0) (amplitude σ) = (-2 * k ^ 2 * σ) • amplitude σ := by
  funext ⟨t,x⟩
  have ht := ((hasDerivAt_id' t).const_mul (-2 * k ^ 2 * σ)).exp
  simpa only [Pi.smul_apply, smul_eq_mul, amplitude, mul_one, one_mul, mul_comm] using
    ((amplitude_smooth σ).time t x).unique ht

end

end TaylorGreen

end JabinWang
