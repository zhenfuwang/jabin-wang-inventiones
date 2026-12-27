import JabinWang.InviscidVersion
import JabinWang.TraceDissipation

/-!
# The integrated Fisher term up to the last time

For positive diffusivity the uniform bound in (15) controls every
prefix and hence the full integral. With zero diffusivity the weighted
term is identically zero even when the bare Fisher integral is infinite.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {τ t : ℝ}

theorem FisherData.continuousOn_totalFisher (hf : FisherData ρ w t)
    (ht : 0 ≤ t) (h : ProbabilityData ρ t) :
    ContinuousOn (fun s => (totalFisher ρ w s).toReal) (Icc 0 t) := by
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  let g := fun i (z : ℝ × (Fin N → Cell d)) => ‖w i z‖ ^ 2 / ρ z.1 z.2
  have hc (i) : ContinuousOn (fun s => ∫ z, g i z ∂(volume.restrict (Ioc 0 s)).prod m)
      (Icc 0 t) := by
    have hi : IntervalIntegrable (fun u => ∫ x, g i (u, x) ∂m) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
      exact (hf.fisher i).integral_prod_left
    have hb := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
    rw [uIcc_of_le ht] at hb
    refine hb.congr fun s hs => ?_
    rw [intervalIntegral.integral_of_le hs.1]
    exact integral_prod _ ((hf.restrict hs.2).fisher i)
  refine (continuousOn_finset_sum Finset.univ (fun i _ => hc i)).congr ?_
  exact fun _ hs => (hf.restrict hs.2).totalFisher_toReal h.measurable (h.nonneg_prefix hs.2)

namespace Inviscid

variable [InnerProductSpace ℝ E] {e : Fin d → E} {F : Cell d → E}
  {f D : Cell d → ℝ} {K : Fin d → Cell d → ℝ} {A L : ℝ}

theorem WeakSolution.fisher_closed (h : WeakSolution ρ w e F f K D A τ t)
    (hd : 0 < d) (ht : 0 < t) (hτ : 0 < τ)
    (hF : BoundedDivergence F f e) (hk : EssentialKernel K D A L)
    (h0 : absoluteKL (jointVolume N d) (ρ 0) ≠ ∞) :
    FisherData ρ w t := by
  let B := absoluteKL (jointVolume N d) (ρ 0) +
    ENNReal.ofReal (N * t * (divergenceSize f + L))
  have hB : B ≠ ∞ := ENNReal.add_ne_top.mpr ⟨h0, ENNReal.ofReal_ne_top⟩
  apply h.toProbabilityData.fisher_closed ht (C := B.toReal / τ)
  filter_upwards [h.dissipation, ae_restrict_mem measurableSet_Icc, (h.gradient hτ).2,
    estimate15_essential hd hτ.le hF hk h.toEnergyPath] with s hdiss hs hw he
  have hb : ENNReal.ofReal τ * totalFisher ρ w s ≤ B :=
    (le_add_self.trans he).trans <| add_le_add le_rfl <| ENNReal.ofReal_le_ofReal <|
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs.2 (Nat.cast_nonneg N))
        (add_nonneg ENNReal.toReal_nonneg hk.div_nonneg)
  refine ⟨hdiss.fisher hτ h.toProbabilityData h0 hs.2 hw, ?_⟩
  rw [le_div_iff₀ hτ, mul_comm]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hτ.le] using ENNReal.toReal_mono hB hb

omit [InnerProductSpace ℝ E] in
theorem weighted_fisher (hp : ProbabilityData ρ t) (ht : 0 ≤ t) (hτ : 0 ≤ τ)
    (hf : 0 < τ → FisherData ρ w t) :
    ContinuousOn (fun s => τ * (totalFisher ρ w s).toReal) (Icc 0 t) ∧
    ∀ s ∈ Icc 0 t, ENNReal.ofReal τ * totalFisher ρ w s ≠ ∞ := by
  rcases hτ.eq_or_lt with hz | hpos
  · subst τ
    simp [continuousOn_const]
  refine ⟨continuousOn_const.mul ((hf hpos).continuousOn_totalFisher ht hp), fun s hs => ?_⟩
  have hu := (hf hpos).restrict hs.2
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ((totalFisher_finite_iff hp.measurable (hp.nonneg_prefix hs.2) hu.measurable).mpr hu)

end Inviscid
end JabinWang
