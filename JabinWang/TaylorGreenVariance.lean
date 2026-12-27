import JabinWang.TaylorGreenMoment
import JabinWang.EmpiricalVariance
import JabinWang.TaylorGreenMatching

/-!
# Sharp initial empirical and vorticity errors for a Taylor–Green test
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

theorem mode_third_moment : (∫ x, mode x ^ 3 ∂torusVolume 2) = 0 := by
  have hp (b : Fin 2 → ℤ) : Function.Periodic (fun x => mode x ^ 3) (fun j => (b j : ℝ)) :=
    fun y => congrArg (fun z : ℝ => z ^ 3) (mode_test.2 b y)
  let a : Cell 2 := Pi.single 0 (1/2)
  have he (x : Cell 2) : mode (x + a) ^ 3 = -(mode x ^ 3) := by
    have h₀ : Waves.sine 0 (x + a) = -Waves.sine 0 x := by
      rw [Waves.sine,Waves.sine,Pi.add_apply,show a 0 = 1/2 by simp [a],Waves.k,
        show (x 0 + 1/2) * (2 * Real.pi) = x 0 * (2 * Real.pi) + Real.pi by ring,
        Real.sin_add_pi]
    have h₁ : Waves.sine 1 (x + a) = Waves.sine 1 x := by simp [Waves.sine,a]
    rw [mode, mode, h₀,h₁]
    ring
  have h := integral_cell_shift hp a
  simp_rw [he] at h
  rw [integral_neg] at h
  linarith

theorem weighted_second_moment (σ : ℝ) :
    (∫ x, density σ 0 x * mode x ^ 2 ∂torusVolume 2) = 1/4 := by
  have hb : BoundedObservable mode := ⟨mode_test.1.continuous.measurable,1,mode_bound⟩
  have he (x) : density σ 0 x * mode x ^ 2 = mode x ^ 2 + mode x ^ 3 / 2 := by
    rw [show density σ 0 x = 1 + mode x / 2 from initial σ x]
    ring
  simp_rw [he]
  rw [integral_add ((hb.pow 2).integrable _) (((hb.pow 3).integrable _).div_const _),
    integral_div, mode_third_moment,mode_second_moment,zero_div,add_zero]

theorem initial_empirical {q : (Fin N → Cell 2) → ℝ} (hN : 0 < N)
    (hq : q =ᵐ[Measure.pi fun _ => torusVolume 2] productDensity N (density σ 0)) :
    empiricalMSE (torusVolume 2) q (density σ 0) mode = (15/64) / N := by
  have hp (x) : 0 ≤ density σ 0 x := by
    rw [initial_eq σ 0]
    exact (by norm_num : (0 : ℝ) ≤ 1/2).trans (bounds le_rfl le_rfl x).1
  rw [empiricalMSE_product hN hq hp ((density_smooth σ).slice 0).1.continuous.measurable
    (mass _ _) ⟨mode_test.1.continuous.measurable,1,mode_bound⟩,
    expectation,weighted_second_moment,amplitude]
  norm_num

theorem initial_vorticity (e : OrthonormalBasis (Fin 2) ℝ E) (hT : 0 < T) (hσ : 0 ≤ σ)
    (hN : 0 < N) (hρ : ProductLaw ρ e (density σ 0) circulation τ T) :
    vorticityMSE scale 1 (ρ 0) (fun x => vorticity σ (0,x)) mode =
      ((15/64) / N) / scale ^ 2 := by
  obtain ⟨v,c,M,U,G,h⟩ := smooth_comparison e hT hσ (by norm_num : (0 : ℝ) < 1/2)
    (reference hσ T) (density_equation σ hT)
  have hs := left_mem_Icc.mpr hT.le
  have hv := h.family.reference
  have he : v 0 = density σ 0 :=
    hv.toTraceReference.eq_of_continuous hT
      (density_smooth σ).1.continuous.continuousOn hv.agree hs
  have hr : restore scale 1 v 0 = fun x => vorticity σ (0,x) := by
    rw [← restoration σ 0]
    funext x
    rw [restore,restore,he]
  rw [← hr, vorticityMSE_eq _ hv.toTraceReference hs mode_test.1.continuous.measurable
    mode_bound, he, initial_empirical hN hρ.initial]

end

end TaylorGreen

end JabinWang
