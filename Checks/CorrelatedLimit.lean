import Checks.LacunaryParity
import Checks.LacunaryZeroField
import Checks.GibbsTheorem
import JabinWang.Theorem1W1InitialLimit
import JabinWang.Theorem1W1InitialGradient
import JabinWang.MarginalScaleRate

/-!
# Chaos and Sobolev convergence from correlated initial densities
-/

namespace JabinWang.Checks.Parity
open MeasureTheory Real Set Filter
open scoped ENNReal Topology RealInnerProductSpace

variable {N k : ℕ} {r : Cell 2 → ℝ} {T t : ℝ}

noncomputable def data (N : ℕ) := constrained base N

theorem cost (hN : 0 < N) :
    particleKL (torusVolume 2) (data N) (Lacunary.density 1 0) = ENNReal.ofReal (log 2 / N) :=
  relative_cost base_pos base_integrable base_mass base_centered hN

theorem initial_limit :
    Tendsto (fun N => particleKL (torusVolume 2) (data N) (Lacunary.density 1 0)) atTop (𝓝 0) := by
  have ht : Tendsto (fun N : ℕ => log 2 / N) atTop (𝓝 0) := by
    simpa only [← mul_div_assoc, mul_one, mul_zero] using
      tendsto_one_div_atTop_nhds_zero_nat.const_mul (log 2)
  have hi := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at hi
  refine hi.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN using (cost hN).symm

/-- A nonsmooth reference, the singular line interaction and correlated
initial laws with a vacuum set of volume one half. -/
theorem rough_limit (hT : 0 < T) :
    ∃ ρ w, InitialLaws data ρ w shearBasis 0 0 lineKernel T (fun _ => 1) ∧
      Tendsto (fun N => intervalKL (ρ N) (Lacunary.density 1) T) atTop (𝓝 0) ∧
      (∀ k, 0 < k → Tendsto
        (fun N => intervalMarginalError k (ρ N) (Lacunary.density 1) T) atTop (𝓝 0)) ∧
      ∀ m : ℕ → ℕ, (∀ᶠ N in atTop, 0 < m N) →
        (Tendsto (fun N => (m N:ℝ)^3 / N) atTop (𝓝 0)) →
        Tendsto (fun N => marginalSobolevError (m N) (ρ N) (w N) shearBasis
          (Lacunary.density 1) T) atTop (𝓝 0) := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hc : (0:ℝ) < 1/2 := by norm_num
  have hF := zero_field shearBasis
  have hr := Lacunary.reference zero_le_one T
  have heq := (equation_zero hT.le).compact
  have hi (N) (hn : 0 < N) :
      particleKL (torusVolume 2) (data N) (Lacunary.density 1 0) ≠ ∞ :=
    (cost hn).trans_ne ENNReal.ofReal_ne_top
  have he : ∀ᶠ N in atTop, ExchangeableDensity (torusVolume 2) (data N) :=
    Eventually.of_forall fun _ => constrained_symmetric _ _
  obtain ⟨ρ, w, v, hw, h, hu⟩ :=
    corollary1_w1_from_initial hT zero_lt_one hc e lineKernel_mem lineKernel_solenoidal.div_mem
      hF MemLp.zero hr heq (ν := fun _ => 1) (fun _ _ => zero_lt_one)
      (p := data) (fun N _ => constrained_nonneg base_pos N)
      (fun _ hn => constrained_mass base_integrable base_mass base_centered hn) hi
  obtain ⟨ha, _, _, hb⟩ := hu tendsto_const_nhds initial_limit
  have hc' := (Lacunary.continuous zero_le_one).continuousOn (s := Icc 0 T ×ˢ univ)
  refine ⟨ρ, w, hw, ha.congr' ?_, fun k hk => (hb he k hk).congr' ?_, fun m hm ht => ?_⟩
  · exact Eventually.of_forall fun N => (h.continuous_estimates hc' N).1.symm
  · exact Eventually.of_forall fun N => ((h.continuous_estimates hc' N).2 k).symm
  apply (hw.gradient_limit zero_lt_one hc e lineKernel_mem lineKernel_solenoidal.div_mem
    hF hr heq he m).2.2
  refine MarginalScale.of_rate (K := log 2) (S := 0) hm ht ?_ (by simp)
  filter_upwards [eventually_gt_atTop 0] with N hn using (cost hn).le

end JabinWang.Checks.Parity
