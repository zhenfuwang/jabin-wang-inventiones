import JabinWang.SingularComparison
import JabinWang.EnergySpace

/-!
# Joint stability of densities and gradients as the viscosity varies
-/

namespace JabinWang
open MeasureTheory Filter Real Finset
open Set (Icc Ioc Ico Ioo)
open scoped ENNReal Topology RealInnerProductSpace ContDiff

namespace SingularFlow
open Inviscid

variable {d : ℕ} {ι : Type*} {A : CellAction d ι} {κ : KernelDistribution d}
  {s t T τ σ c b B C B' C' M L : ℝ}
  {r v : ℝ → Cell d → ℝ} {ψ : Cell d → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ}
  {p q : ℝ × Cell d → ℝ} {P Q : ℝ → Fin d → Cell d → ℝ}
  {w : ℕ → ℝ → Cell d → ℝ} {u : ℕ → ℝ × Cell d → ℝ} {ν : ℕ → ℝ}

open FlowEnergy (energy integratedGap selected_eq)

theorem energy_symm (p q : ℝ × Cell d → ℝ) (t : ℝ) : energy p q t = energy q p t := by
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  ring

theorem penalty_limit (hν : Tendsto ν atTop (𝓝 τ)) (α C : ℝ) :
    Tendsto (fun n => penalty α τ (ν n) C) atTop (𝓝 0) := by
  simpa [penalty] using (((hν.sub_const τ).pow 2).div_const α).mul_const (C^2)

theorem Comparison.combined (h : Comparison r v p q κ f T c b B C B' C' τ σ)
    (hτ : 0 < τ) (ht : t ∈ Icc 0 T) :
    energy q p t + τ * integratedGap (canonicalGrad r) (canonicalGrad v) t ≤
      FlowEnergy.upper d (growth κ f (τ/2) C B' C') (penalty (τ/2) τ σ C') T
        (squareGap (torusVolume d) (r 0) (v 0)) := by
  have ha := h.bound (τ/2) (half_pos hτ) (half_le_self hτ.le) t ht
  rw [show 2*(τ-τ/2) = τ by ring,energy_symm] at ha
  exact ha.trans (FlowEnergy.upper_mono (growth_nonneg κ f (half_pos hτ) h.first B' C')
    (squareGap_nonneg _ _ _) (penalty_nonneg (half_pos hτ).le _ _ _) ht.2)

/-- The right sides in the comparisons can be chosen independent of
time, including when the initial data vary. -/
theorem error_limit (hν : Tendsto ν atTop (𝓝 τ))
    (h₀ : Tendsto (fun n => squareGap (torusVolume d) (r 0) (w n 0)) atTop (𝓝 0))
    (κ : KernelDistribution d) (f : Cell d → ℝ) (C B' C' T : ℝ) :
    Tendsto (fun n => FlowEnergy.upper d (growth κ f (τ/2) C B' C')
      (penalty (τ/2) τ (ν n) C') T (squareGap (torusVolume d) (r 0) (w n 0))) atTop (𝓝 0) :=
  FlowEnergy.upper_tendsto h₀ (penalty_limit hν (τ/2) C') d _ _

theorem uniform_square (hτ : 0 < τ)
    (h : ∀ n, Comparison r (w n) p (u n) κ f T c b B C B' C' τ (ν n))
    (hν : Tendsto ν atTop (𝓝 τ))
    (h₀ : Tendsto (fun n => squareGap (torusVolume d) (r 0) (w n 0)) atTop (𝓝 0)) :
    TendstoUniformlyOn (fun n => energy (u n) p) (fun _ => 0) atTop (Icc 0 T) := by
  have hu := error_limit hν h₀ κ f C B' C' T
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [hu.eventually (gt_mem_nhds hε)] with n hn
  intro t ht
  rw [dist_zero_left,Real.norm_of_nonneg (show 0 ≤ energy (u n) p t from squareGap_nonneg _ _ _)]
  exact (le_add_of_nonneg_right (mul_nonneg hτ.le (FlowEnergy.integrated_nonneg _ _ ht.1))).trans_lt
    (((h n).combined hτ ht).trans_lt hn)

theorem uniform_gradient (hτ : 0 < τ)
    (h : ∀ n, Comparison r (w n) p (u n) κ f T c b B C B' C' τ (ν n))
    (hν : Tendsto ν atTop (𝓝 τ))
    (h₀ : Tendsto (fun n => squareGap (torusVolume d) (r 0) (w n 0)) atTop (𝓝 0)) :
    TendstoUniformlyOn (fun n => integratedGap (canonicalGrad r) (canonicalGrad (w n)))
      (fun _ => 0) atTop (Icc 0 T) := by
  have hu := error_limit hν h₀ κ f C B' C' T
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [hu.eventually (gt_mem_nhds (mul_pos hτ hε))] with n hn
  intro t ht
  rw [dist_zero_left,Real.norm_of_nonneg (FlowEnergy.integrated_nonneg _ _ ht.1)]
  have he : 0 ≤ energy (u n) p t := squareGap_nonneg _ _ _
  exact lt_of_mul_lt_mul_left ((le_add_of_nonneg_left he).trans_lt
    (((h n).combined hτ ht).trans_lt hn)) hτ.le

theorem uniform_density (hτ : 0 < τ)
    (h : ∀ n, Comparison r (w n) p (u n) κ f T c b B C B' C' τ (ν n))
    (hν : Tendsto ν atTop (𝓝 τ))
    (h₀ : Tendsto (fun n => squareGap (torusVolume d) (r 0) (w n 0)) atTop (𝓝 0)) :
    TendstoUniformlyOn u p atTop (Icc 0 T ×ˢ Set.univ) :=
  FlowEnergy.uniform_spatial (fun n => (h n).right) (h 0).left (h 0).second (h 0).first
    (uniform_square hτ h hν h₀)

end SingularFlow

end JabinWang
