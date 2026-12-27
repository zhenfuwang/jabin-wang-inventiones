import JabinWang.SignedTrace

/-!
# A uniform empirical estimate for the signed vorticity in equation (4)
-/

namespace JabinWang
namespace SquareGreen

open MeasureTheory Filter Set Inviscid
open scoped Topology ContDiff

noncomputable section

variable {r : ℝ → Cell 2 → ℝ} {T σ Γ c M s : ℝ} {φ : ℝ × Cell 2 → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every vortex has the same circulation Γ/a in the normalized
probability formulation. The final error estimate is for the original
signed vorticity. The test is chosen before observing the sample. -/
theorem corollary1_signed_vorticity (hT : 0 < T) (hσ : 0 < σ)
    (e : OrthonormalBasis (Fin 2) ℝ E)
    (hr : SignedData r T) (heq : Equation4 Γ r σ T) :
    ∃ (a b : ℝ) (v : ℝ → Cell 2 → ℝ) (ρ : ∀ N : ℕ, ℝ → (Fin N → Cell 2) → ℝ),
      let K := functionKernel (biot (Γ / a))
      let C := Real.exp (FirstOrder.quadraticGrowth K σ a
        (FirstOrder.size (affine a b r) T) * T) - 1
      0 < a ∧ SignedTrace r (restore a b v) Γ σ T ∧
      InitialFamily (fun N => productDensity N (affine a b r 0)) ρ (affine a b r) v
        e 0 0 K T σ a (fun _ => σ) ∧
      ∀ N, 0 < N →
        (∃ w, FunctionEntropySolution (ρ N) w e 0 0 (biot (Γ / a)) 0 σ T) ∧
        intervalKL (ρ N) v T ≤ ENNReal.ofReal (C / N) ∧
        ∀ q ∈ Icc 0 T, ∀ ψ : Cell 2 → ℝ, Measurable ψ → (∀ x, |ψ x| ≤ 1) →
          vorticityMSE a b (ρ N q) (restore a b v q) ψ ≤
            4 * (C + Real.log (Real.sqrt 2)) / (N * a ^ 2) := by
  obtain ⟨a,b,ha,hd,hv,_⟩ := hr.normalize hT.le heq
  obtain ⟨v,ρ,h,hu,_⟩ := corollary1_vorticity hT hσ ha e hd hv
  refine ⟨a,b,v,ρ,?_⟩
  intro K C
  have hc : 0 ≤ C := sub_nonneg.mpr (Real.one_le_exp_iff.mpr
    (mul_nonneg (FirstOrder.quadraticGrowth_nonneg K hσ _ _) hT.le))
  have hl : 0 ≤ Real.log (Real.sqrt 2) :=
    Real.log_nonneg (Real.one_le_sqrt.mpr (by norm_num))
  refine ⟨ha, restore_trace hT.le ha e h.toReferenceVersion h.regularity h.equation, h,
    fun N hN => ⟨(hu N hN).1, (hu N hN).2.1, ?_⟩⟩
  intro q hq ψ hm hb
  have hrate := h.toSelectedFamily.empirical_rate hN hc (hu N hN).2.1
  have hx : empiricalRisk (torusVolume 2) (ρ N q) (v q) ≤ intervalEmpiricalRisk (ρ N) v T :=
    le_iSup₂_of_le q hq le_rfl
  have hle : empiricalMSE (torusVolume 2) (ρ N q) (v q) ψ ≤
      4 * (C + Real.log (Real.sqrt 2)) / N :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      ((empiricalMSE_le_risk hm hb).trans (hx.trans hrate))
  rw [vorticityMSE_eq _ h.toTraceReference hq hm hb, ← div_div]
  exact div_le_div_of_nonneg_right hle (sq_nonneg _)

end

end SquareGreen

end JabinWang
