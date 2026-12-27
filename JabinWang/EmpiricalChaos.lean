import JabinWang.EmpiricalTrace
import JabinWang.ClosedChaos

/-!
# Corollary 1 for the empirical measure
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {N d : ℕ} {T σ σN c θ : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d} {r v : ℝ → Cell d → ℝ}
  {τ : ℕ → ℝ} {p : ∀ N : ℕ, (Fin N → Cell d) → ℝ}
  {e : Fin d → E} {ρ : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ}
  {q : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ}
  {k : ℕ} {m : ℕ → ℕ} {C : ℝ}


namespace SelectedFamily

variable {Regular : (ℝ → Cell d → ℝ) → Prop}
    (h : SelectedFamily ρ q r v e F f κ T σ c τ Regular)
include h

theorem empirical_eq (hN : 0 < N) (h0 : particleKL (torusVolume d) (ρ N 0) (r 0) ≠ ∞) :
    intervalEmpiricalRisk (q N) v T = essentialEmpiricalRisk (ρ N) r T := by
  obtain ⟨_,hw,_⟩ := (h.law N hN).equation
  exact ((h.law N hN).traces h0).intervalEmpiricalRisk_eq hw.toProbabilityData h.toReferenceVersion

theorem empirical_bound (hN : 0 < N) :
    intervalEmpiricalRisk (q N) v T ≤
      4 * (intervalKL (q N) v T + ENNReal.ofReal (Real.log (Real.sqrt 2) / N)) := by
  obtain ⟨_,_,hw⟩ := (h.law N hN).equation
  refine iSup₂_le fun s hs => ?_
  have hu := empiricalRisk_le hN (ae_of_all _ (hw.nonneg s)) (hw.mass s hs)
    (h.pos hs) (h.measurable hs) (h.density s hs).2
  exact hu.trans (mul_le_mul_of_nonneg_left (add_le_add_right
    (particleKL_le_intervalKL hs) _) (zero_le _))

theorem empirical_rate (hN : 0 < N) (hC : 0 ≤ C)
    (hu : intervalKL (q N) v T ≤ ENNReal.ofReal (C / N)) :
    intervalEmpiricalRisk (q N) v T ≤
      ENNReal.ofReal (4 * (C + Real.log (Real.sqrt 2)) / N) := by
  refine (h.empirical_bound hN).trans ?_
  rw [mul_div_assoc,add_div,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_add (by positivity) (div_nonneg
      (Real.log_nonneg (Real.one_le_sqrt.mpr (by norm_num))) (by positivity))]
  exact mul_le_mul_of_nonneg_left (add_le_add_right hu _) (zero_le _)

theorem empirical_tendsto (hlim : Tendsto τ atTop (𝓝 σ))
    (h0 : Tendsto (fun N => particleKL (torusVolume d) (ρ N 0) (r 0)) atTop (𝓝 0)) :
    Tendsto (fun N => intervalEmpiricalRisk (q N) v T) atTop (𝓝 0) ∧
    Tendsto (fun N => essentialEmpiricalRisk (ρ N) r T) atTop (𝓝 0) := by
  have ht : Tendsto (fun N : ℕ => Real.log (Real.sqrt 2) / N) atTop (𝓝 0) := by
    simpa only [← mul_div_assoc,mul_one,mul_zero] using tendsto_one_div_atTop_nhds_zero_nat.const_mul (Real.log (Real.sqrt 2))
  have hu := ENNReal.Tendsto.const_mul (a := 4)
    ((h.tendsto hlim h0).1.add (ENNReal.tendsto_ofReal ht)) (Or.inr (by norm_num))
  rw [ENNReal.ofReal_zero,add_zero,mul_zero] at hu
  have hl : Tendsto (fun N => intervalEmpiricalRisk (q N) v T) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun _ => zero_le _) ?_
    filter_upwards [eventually_gt_atTop 0] with N hN using h.empirical_bound hN
  refine ⟨hl,hl.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0,h0.eventually (gt_mem_nhds ENNReal.zero_lt_top)]
    with N hn hi using h.empirical_eq hn hi.ne

end SelectedFamily

theorem corollary1_empirical (hT : 0 < T) (hσ : 0 < σ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e)
    (hr : TorusReference r T c) (heq : CompactFluxEquation κ F r e σ T)
    (hτ : ∀ N, 0 < N → 0 < τ N)
    (hsol : ∀ N, 0 < N → EntropySolution (ρ N) e F f κ (τ N) T)
    (hlim : Tendsto τ atTop (𝓝 σ))
    (h0 : Tendsto (fun N => particleKL (torusVolume d) (ρ N 0) (r 0)) atTop (𝓝 0)) :
    ∃ v q, SelectedFamily ρ q r v e F f κ T σ c τ ∧
      Tendsto (fun N => intervalEmpiricalRisk (q N) v T) atTop (𝓝 0) ∧
      Tendsto (fun N => essentialEmpiricalRisk (ρ N) r T) atTop (𝓝 0) := by
  obtain ⟨v,q,h⟩ := theorem1_family hT hσ hc e hk hd hF hr heq hτ hsol
  exact ⟨v,q,h,h.empirical_tendsto hlim h0⟩

end JabinWang
