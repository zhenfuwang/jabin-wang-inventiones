import JabinWang.VortexUniformComparison
import JabinWang.EmpiricalChaos

/-!
# Viscosity-uniform chaos estimates from product initial data for the vortex equation
-/

namespace JabinWang
namespace SquareGreen

open MeasureTheory Set Filter Inviscid
open scoped ENNReal Topology

noncomputable section

variable {N : ℕ} {T t σ τ c B J M Γ A U G : ℝ} {r v : ℝ → Cell 2 → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin 2 → E} {ρ : ℝ → (Fin N → Cell 2) → ℝ}

variable {C δ : ℝ}

def riskConstant (C : ℝ) := 4 * (C + Real.log (Real.sqrt 2))

theorem riskConstant_nonneg (hC : 0 ≤ C) : 0 ≤ riskConstant C := by
  have hl := Real.log_nonneg (Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2))
  unfold riskConstant
  positivity

/-- All bounds are uniform in time, including the terminal law. -/
structure ProductEstimates (ρ : ℝ → (Fin N → Cell 2) → ℝ) (r : ℝ → Cell 2 → ℝ)
    (T C δ : ℝ) : Prop where
  entropy : intervalKL ρ r T ≤ ENNReal.ofReal (C * δ)
  marginal : ∀ m, 0 < m →
    intervalMarginalError m ρ r T ≤ ENNReal.ofReal (Real.sqrt (2 * m * C * δ))
  empirical : intervalEmpiricalRisk ρ r T ≤ ENNReal.ofReal (riskConstant C * δ)

theorem ProductLaw.estimates (h : ProductLaw ρ e (r 0) Γ τ T) (hN : 0 < N)
    (hr : SmoothReference r T c) (hc : 0 < c) (hC : 0 ≤ C)
    (hδ : 1 / (N : ℝ) ≤ δ) (hkl : intervalKL ρ r T ≤ ENNReal.ofReal (C * δ)) :
    ProductEstimates ρ r T C δ := by
  have hd := le_trans (by positivity : (0 : ℝ) ≤ 1 / N) hδ
  have hp (s : ℝ) (hs : s ∈ Icc 0 T) (x : Cell 2) := hc.trans_le (hr.lower s hs x)
  have hm (s : ℝ) : Measurable (ρ s) :=
    h.limit.measurable.comp (measurable_const.prodMk measurable_id)
  refine ⟨hkl, fun m hm' => iSup₂_le fun s hs => ?_, iSup₂_le fun s hs => ?_⟩
  · have hb := (h.symmetric hs).marginalError_le hm' (ae_of_all _ (h.limit.nonneg s))
      (h.limit.mass s hs) (hm s) (hp s hs) (hr.slice s).1.continuous.measurable (hr.mass s hs)
    have ht := (particleKL_le_intervalKL (q := ρ) (v := r) hs).trans hkl
    refine hb.trans ((ENNReal.rpow_le_rpow
      (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (2 : ℝ≥0∞) * m))
      (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_)
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      mul_assoc (2 * (m : ℝ)), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by norm_num)]
    simp [ENNReal.ofReal_mul hC]
  have hb := empiricalRisk_le hN (ae_of_all _ (h.limit.nonneg s)) (h.limit.mass s hs)
    (hp s hs) (hr.slice s).1.continuous.measurable (hr.mass s hs)
  have hl := Real.log_nonneg (Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2))
  have hx : Real.log (Real.sqrt 2) / N ≤ Real.log (Real.sqrt 2) * δ := by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hδ hl
  rw [riskConstant, mul_assoc, add_mul, ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_ofNat]
  exact hb.trans (mul_le_mul_of_nonneg_left (add_le_add
    ((particleKL_le_intervalKL hs).trans hkl) (ENNReal.ofReal_le_ofReal hx)) (zero_le _))

/-- Both particle construction and error estimates hold without any
lower bound on positive particle viscosities uniform in the particle count. -/
theorem theorem2_product_vorticity (e : OrthonormalBasis (Fin 2) ℝ E)
    (hT : 0 < T) (hσ : 0 ≤ σ) (hc : 0 < c) (hr : SmoothReference r T c)
    (he : Equation4 Γ r σ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∀ τ : ℝ, 0 < τ →
      (∃ ρ : ℝ → (Fin N → Cell 2) → ℝ, ProductLaw ρ e (r 0) Γ τ T) ∧
      ∀ ρ : ℝ → (Fin N → Cell 2) → ℝ, ProductLaw ρ e (r 0) Γ τ T →
        ProductEstimates ρ r T C (errorScale N σ τ) := by
  obtain ⟨v,c',M,U,G,h⟩ := smooth_comparison e hT hσ hc hr he
  have hA := (biot_velocity Γ).nonneg
  have hc' := uniformConstant_pos h.pos.le hA hT.le
  refine ⟨_,hc',fun N hN τ hτ => ⟨product_law hN hT hτ e Γ h.family.reference,?_⟩⟩
  intro ρ hp
  have hl := (hp.comparison hN hT h.family hr.smooth.continuous.continuousOn).1
  exact hp.estimates hN hr hc hc'.le (le_add_of_nonneg_right (abs_nonneg _))
    (linear_bound hN h.pos.le hA (hp.initial_kl hT.le h.family.reference) hl)

end

end SquareGreen

end JabinWang
