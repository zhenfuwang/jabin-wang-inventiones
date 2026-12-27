import JabinWang.TaylorGreenVariance
import JabinWang.FluidPointRisk

/-!
# Exact tested velocity risk and divergence of the pointwise error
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

def velocityMode (x : Cell 2) := Waves.sine 0 x * Waves.cosine 1 x

theorem velocityMode_test : PeriodicTest velocityMode := by
  have h := Waves.sine_test (0 : Fin 2)
  have g := Waves.cosine_test (1 : Fin 2)
  exact ⟨h.1.mul g.1,fun b x => by rw [velocityMode, velocityMode, h.2 b x, g.2 b x]⟩

theorem velocityMode_bound (x : Cell 2) : |velocityMode x| ≤ 1 := by
  rw [velocityMode,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Waves.cosine_bound 1 x)).trans
    (Waves.sine_bound 0 x)

private def shift : Cell 2 := Pi.single 1 (1/4)

private theorem shifted_vorticity (x : Cell 2) :
    vorticity 0 (0,x + shift) = 2 * k * velocityMode x := by
  have h₀ : Waves.sine 0 (x + shift) = Waves.sine 0 x := by simp [Waves.sine,shift]
  have h₁ : Waves.sine 1 (x + shift) = Waves.cosine 1 x := by
    rw [Waves.sine,Waves.cosine,Pi.add_apply,show shift 1 = 1/4 by simp [shift],Waves.k,
      show (x 1 + 1/4) * (2 * Real.pi) = x 1 * (2 * Real.pi) + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two]
  simp [vorticity,ss,amplitude,sine,h₀,h₁,velocityMode]

private theorem shifted_velocity (x : Cell 2) :
    velocity 0 0 (0,x + shift) = -mode x := by
  have h₀ : Waves.sine 0 (x + shift) = Waves.sine 0 x := by simp [Waves.sine,shift]
  have h₁ : Waves.cosine 1 (x + shift) = -Waves.sine 1 x := by
    rw [Waves.cosine,Waves.sine,Pi.add_apply,show shift 1 = 1/4 by simp [shift],Waves.k,
      show (x 1 + 1/4) * (2 * Real.pi) = x 1 * (2 * Real.pi) + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two]
  simp [velocity_zero,sc,amplitude,sine,cosine,h₀,h₁,mode]

/-- A quarter-period translation identifies the adjoint response
without evaluating the singular Fourier integral directly. -/
theorem mode_response (y : Cell 2) : response 0 velocityMode y = 2 * scale * mode y := by
  have hv := (flow_eq 0 0 0 (y + shift)).trans (shifted_velocity y)
  rw [flow,convolution_flip ((biot_integrable 1).density 0)
    ((vorticity_smooth 0).slice 0).2] at hv
  have he (x : Cell 2) : vorticity 0 (0,y + shift - x) = 2 * k * velocityMode (y - x) := by
    rw [show y + shift - x = y - x + shift by abel, shifted_vorticity]
  have hr : response 0 velocityMode y = -flow 1 velocityMode 0 y := by
    rw [response,flow,cellConvolution,← integral_neg]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      dsimp only
      rw [show x - y = -(y - x) by abel,biot_odd,neg_mul]
  simp_rw [he, mul_left_comm _ (2 * k)] at hv
  rw [integral_const_mul] at hv
  rw [hr,flow,convolution_flip ((biot_integrable 1).density 0) velocityMode_test.2,
    scale,circulation]
  have hk := k_pos
  field_simp
  linarith

private theorem vorticityMSE_scale (c : ℝ) (a b : ℝ) (q : (Fin N → Cell 2) → ℝ)
    (w ψ : Cell 2 → ℝ) :
    vorticityMSE a b q w (fun y => c * ψ y) = c ^ 2 * vorticityMSE a b q w ψ := by
  rw [vorticityMSE,vorticityMSE,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  simp only [estimate,mul_left_comm (w _) c,integral_const_mul]
  ring

theorem initial_velocity (e : OrthonormalBasis (Fin 2) ℝ E) (hT : 0 < T) (hσ : 0 ≤ σ)
    (hN : 0 < N) (hρ : ProductLaw ρ e (density σ 0) circulation τ T) :
    velocityMSE scale (ρ 0) (velocity σ) 0 0 velocityMode = (15/16) / N := by
  have hp : probe 0 velocityMode = fun y => (2 * scale / probeBound 0) * mode y := by
    funext y
    rw [probe, mode_response, div_mul_eq_mul_div]
  rw [(equation5 σ T).velocityMSE_eq (velocity_smooth σ) (mean_velocity σ 0)
    (left_mem_Icc.mpr hT.le) _ _ 0 velocityMode_test.1.continuous.measurable velocityMode_bound,
    curl_velocity,hp,vorticityMSE_scale,initial_vorticity e hT hσ hN hρ]
  have hs := scale_pos
  have hb := probeBound_pos 0
  field_simp
  ring

theorem pointwise_velocity (hN : 0 < N)
    (hρ : ProductLaw ρ e (density σ 0) circulation τ T) (i : Fin 2) (x : Cell 2) :
    pointRisk scale (ρ 0) i x (velocity σ i (0,x)) = ⊤ := by
  refine pointRisk_initial hN scale_pos.ne' (by norm_num : (0 : ℝ) < 1/2) ?_
    hρ.initial _ _ _
  intro y
  rw [initial_eq σ 0]
  exact (bounds le_rfl le_rfl y).1

end

end TaylorGreen

end JabinWang
