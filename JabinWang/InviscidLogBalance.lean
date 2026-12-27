import JabinWang.InviscidClosure
import JabinWang.RowApproximation

/-!
# The viscosity error in (43)

Only the viscosity mismatch is multiplied by the score supremum.
At equal diffusivities the argument does not use this supremum.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set Finset
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {e : Fin d → E} {F : Cell d → E}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {f D : Cell d → ℝ}
  {K : Fin d → Cell d → ℝ} {r : ℝ → Cell d → ℝ} {g : ℝ → Fin d → Cell d → ℝ}
  {σ τ t s G : ℝ}

def ScoreBound (e : Fin d → E) (g : ℝ → Fin d → Cell d → ℝ) (G t : ℝ) : Prop :=
  ∀ᵐ q ∂volume.restrict (Icc 0 t), ∀ x, ‖gradientVector e g (q, x)‖ ≤ G

theorem gradient_measurable (e : Fin d → E)
    (hg : ∀ j, Measurable (fun z : ℝ × Cell d => g z.1 j z.2)) :
    StronglyMeasurable (gradientVector e g) := by
  let b (j : Fin d) (z : ℝ × Cell d) := g z.1 j z.2 • e j
  have hb (j : Fin d) (_ : j ∈ Finset.univ) : StronglyMeasurable (b j) :=
    (hg j).stronglyMeasurable.smul stronglyMeasurable_const
  have he : gradientVector e g = ∑ j, b j := by
    funext z
    rw [Finset.sum_apply]
    rfl
  rw [he]
  exact Finset.stronglyMeasurable_sum _ hb

theorem score_error (hτ : 0 ≤ τ) (hp : ProbabilityData ρ t) (hs : s ∈ Icc 0 t)
    (hg : ∀ j, Measurable (fun z : ℝ × Cell d => g z.1 j z.2))
    (hG : σ ≠ τ → ScoreBound e g G t) :
    let ν := particleLaw (jointVolume N d) ρ s
    let q := fun z => mismatch σ τ * movingSum N (testPower e g) z
    Integrable q ν ∧ (∫ z, q z ∂ν) ≤ N * (mismatch σ τ * G ^ 2 * s) := by
  intro ν q
  by_cases he : σ = τ
  · simp [q, he, mismatch]
  have hm := mismatch_nonneg σ hτ
  haveI := hp.spacetime_finite hs.2
  have hq : Measurable q := by
    unfold q movingSum
    apply Measurable.const_mul
    apply Finset.measurable_sum
    intro i _
    exact (((gradient_measurable e hg).norm.measurable.pow_const 2).comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))
  have hb : ∀ᵐ z ∂ν, ‖q z‖ ≤ mismatch σ τ * (N * G ^ 2) := by
    filter_upwards [particleLaw_ae_first ρ hs (hG he)] with z hz
    have hsum : movingSum N (testPower e g) z ≤ N * G ^ 2 := by
      refine (sum_le_sum (s := Finset.univ) (fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hz (z.2 i)) 2)).trans_eq ?_
      simp
    have hpos : 0 ≤ q z := mul_nonneg hm (sum_nonneg fun _ _ => sq_nonneg _)
    rw [Real.norm_of_nonneg hpos]
    exact mul_le_mul_of_nonneg_left hsum hm
  refine ⟨(integrable_const _).mono' hq.aestronglyMeasurable hb,
    (Real.le_norm_self _).trans ((norm_integral_le_of_norm_le_const hb).trans_eq ?_)⟩
  rw [measureReal_def, hp.spacetime_mass hs.2, ENNReal.toReal_ofReal hs.1]
  ring

theorem Admissible.log_balance (h :
    Admissible ρ w e F f K D σ τ t (referenceFields e F f K D σ r g))
    (hp : ProbabilityData ρ t) (hτ : 0 ≤ τ) (hσ : τ = 0 → σ = 0)
    (hg : ∀ j, Measurable (fun z : ℝ × Cell d => g z.1 j z.2))
    (hG : σ ≠ τ → ScoreBound e g G t) : LogBalance ρ r w f K D g σ τ G t := by
  filter_upwards [h, ae_restrict_mem measurableSet_Icc] with s hs hst
  obtain ⟨hi, hl⟩ := score_error hτ hp hst hg hG
  have he := integral_add hs.1 hi
  dsimp only [referenceFields] at he hs
  simp_rw [evaluatedRate_log e F f K D σ τ r g hσ, sub_add_cancel] at he
  dsimp only
  rw [he]
  simp_rw [evaluatedRate_log e F f K D σ τ r g hσ] at hs
  exact add_le_add hs.2 hl

end JabinWang.Inviscid
