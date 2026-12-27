import JabinWang.EnergySelection

/-!
# Uniform convergence of a family up to zero viscosity
-/

namespace JabinWang
open MeasureTheory Filter Real Finset
open Set (Icc Ioc Ico Ioo)
open scoped ENNReal Topology RealInnerProductSpace

namespace FlowEnergy

open Inviscid

variable {d : ℕ} {s t T σ τ c b B C M L R S B' C' : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {K : Fin d → Cell d → ℝ} {f D : Cell d → ℝ}
  {p q a z : ℝ × Cell d → ℝ} {P Q : ℝ → Fin d → Cell d → ℝ}
  {h : ℕ → ℝ}
  {r v : ℝ → Cell d → ℝ}
  {A ε X : ℝ} {ν : ℕ → ℝ} {u : ℕ → ℝ → Cell d → ℝ} {w : ℕ → ℝ × Cell d → ℝ}

theorem upper_mono (hA : 0 ≤ A) (hX : 0 ≤ X) (hε : 0 ≤ ε) (ht : t ≤ T) :
    upper d A ε t X ≤ upper d A ε T X := by
  have he : exp (A * t) ≤ exp (A * T) := exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ht hA)
  have hr : RelativeFlow.response A t ≤ RelativeFlow.response A T := by
    unfold RelativeFlow.response
    split
    · exact ht
    exact div_le_div_of_nonneg_right (sub_le_sub_right he 1) hA
  exact add_le_add (mul_le_mul_of_nonneg_right he hX) (mul_le_mul_of_nonneg_right hr (by positivity))

theorem upper_tendsto {x y : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 0))
    (hy : Tendsto y atTop (𝓝 0)) (d : ℕ) (A T : ℝ) :
    Tendsto (fun n => upper d A (y n) T (x n)) atTop (𝓝 0) := by
  simpa [upper] using (hx.const_mul (exp (A*T))).add
    ((hy.const_mul (d:ℝ)).const_mul (RelativeFlow.response A T))

theorem rootCost_tendsto (hν : Tendsto ν atTop (𝓝 σ)) (C C' : ℝ) :
    Tendsto (fun n => rootCost (ν n) σ C C') atTop (𝓝 0) := by
  simpa [rootCost] using (((hν.sqrt.sub_const (√σ)).pow 2).const_mul 2).mul_const (C*C')

/-- Viscosity and initial data can vary simultaneously. The limiting
viscosity may vanish and no density needs a positive lower bound. -/
theorem uniform_energy (hA : 0 ≤ A) (hσ : 0 ≤ σ) (hn : ∀ n, 0 ≤ ν n)
    (hc : ∀ n, Comparison (u n) v (w n) q T c b B C B' C' A (ν n) σ)
    (hν : Tendsto ν atTop (𝓝 σ))
    (h₀ : Tendsto (fun n => squareGap (torusVolume d) (u n 0) (v 0)) atTop (𝓝 0)) :
    TendstoUniformlyOn (fun n => energy (w n) q) (fun _ => 0) atTop (Icc 0 T) := by
  have hu := upper_tendsto h₀ (rootCost_tendsto hν C C') d A T
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [hu.eventually (gt_mem_nhds hε)] with n hn'
  intro t ht
  have he := (hc n).bound (DiffusionCost.root (hn n) hσ C C') t ht
  have hr : 0 ≤ rootCost (ν n) σ C C' := mul_nonneg (by positivity)
    (mul_nonneg (hc n).first (hc n).second)
  rw [dist_zero_left,Real.norm_of_nonneg (show 0 ≤ energy (w n) q t from squareGap_nonneg _ _ _)]
  exact he.trans_lt ((upper_mono hA (squareGap_nonneg _ _ _) hr ht.2).trans_lt hn')

theorem uniform_of_continuous (hT : 0 < T) (hA : 0 ≤ A) (hσ : 0 ≤ σ) (hn : ∀ n, 0 ≤ ν n)
    (hc : ∀ n, Comparison (u n) v (w n) q T c b B C B' C' A (ν n) σ)
    (hν : Tendsto ν atTop (𝓝 σ))
    (h₀ : Tendsto (fun n => squareGap (torusVolume d) (u n 0) (v 0)) atTop (𝓝 0))
    (hu : ∀ n, ContinuousOn (Function.uncurry (u n)) (Icc 0 T ×ˢ Set.univ))
    (hv : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ Set.univ)) :
    TendstoUniformlyOn (fun n t => squareGap (torusVolume d) (u n t) (v t))
      (fun _ => 0) atTop (Icc 0 T) := by
  have he := uniform_energy hA hσ hn hc hν h₀
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp he ε hε] with n hh
  intro t ht
  rw [← selected_eq (hc n).left hT (hu n) ht, ← selected_eq (hc n).right hT hv ht]
  exact hh t ht

end FlowEnergy

end JabinWang
