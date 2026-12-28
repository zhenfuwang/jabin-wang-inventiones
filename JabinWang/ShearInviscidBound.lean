import JabinWang.ShearSpeedEstimate
import JabinWang.WeakMoments

/-!
# A necessary boundedness condition without viscosity
-/

namespace JabinWang

open MeasureTheory Filter Set Waves
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace ShearRegularity

variable {d : ℕ} {i : Fin d} {a b c B C M L T σ t p q : ℝ}
  {f g v z : Cell d → ℝ} {r : ℝ → Cell d → ℝ}

open FlowEnergy Inviscid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {κ : KernelDistribution d} {u : ℝ × Cell d → ℝ}
  {P : Fin d → Cell d → ℝ} {F : Cell d → E}

/-- Uniform control for real exponents above one recovers the essential
supremum, even though the good set may initially depend on the exponent. -/
theorem bounded_of_moments {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {g : X → ℝ} (hg : Measurable g) (hB : 0 < B)
    (h : ∀ p : ℝ, 1 < p → MemLp g (ENNReal.ofReal p) μ ∧
      (eLpNorm g (ENNReal.ofReal p) μ).toReal ≤ B) : ∀ᵐ x ∂μ, |g x| ≤ B := by
  have ht (p : ℝ) (hp : 1 < p) : WeakTail μ p g B := by
    obtain ⟨hi,hb⟩ := h p hp
    have hp' := zero_lt_one.trans hp
    have hj := hi.integrable_norm_rpow'
    rw [ENNReal.toReal_ofReal hp'.le] at hj
    have hn : 0 ≤ (∫ x, ‖g x‖ ^ p ∂μ) :=
      integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
    rw [hi.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp').ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp'.le, ENNReal.toReal_ofReal (Real.rpow_nonneg hn _)] at hb
    apply WeakTail.of_moment hp' hB hg hj
    exact (Real.rpow_inv_rpow hn hp'.ne').symm.le.trans
      (Real.rpow_le_rpow (Real.rpow_nonneg hn _) hb hp'.le)
  have hu (t : ℚ) : ∀ᵐ x ∂μ, B < (t : ℝ) → |g x| < t := by
    by_cases hBt : B < (t : ℝ)
    · have h0 := hB.trans hBt
      have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hB.le h0.le)
        ((div_lt_one h0).mpr hBt)
      have hz : μ.real {x | (t : ℝ) ≤ |g x|} ≤ 0 := by
        refine ge_of_tendsto hlim ?_
        filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
        simpa only [Real.rpow_natCast] using (ht n (by exact_mod_cast hn)).tail t h0
      have hs := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
        (le_antisymm hz measureReal_nonneg)
      simpa only [ae_iff,hBt,true_implies,not_lt] using hs
    exact ae_of_all _ fun _ h' => False.elim (hBt h')
  filter_upwards [ae_all_iff.mpr hu] with x hx
  by_contra! hlt
  obtain ⟨t,ht,hx'⟩ := exists_rat_btwn hlt
  exact (hx t ht).not_ge hx'.le

/-- For the inviscid equation the bounded first derivative already
forces the shear to be essentially bounded. -/
theorem Profile.bounded_of_inviscid (hf : Profile i f) (hT : 0 < T) (ha : 0 < a)
    (hr : W1Reference r T c B C) (he : Orthonormal ℝ e)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (h : CompactFluxEquation κ (shear i e f) r e 0 T)
    (h0 : r 0 =ᵐ[torusVolume d] datum i a) :
    MemLp f ∞ (torusVolume d) := by
  obtain ⟨t,ht,hh⟩ := hf.estimate hT ha hr he hk hd h h0
  have ht' := ht.1
  have hk' := k_pos
  have hb := cost_nonneg κ hr.density_nonneg
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hr.gradient_nonneg)
  have hp : 0 < (a/4/t + cost κ B (d*C) + 0) / (k * (a/4)) := by positivity
  refine memLp_top_of_bound hf.measurable.aestronglyMeasurable _
    (bounded_of_moments hf.measurable hp fun p hp' => ?_)
  exact hh _ _ _ (Real.HolderConjugate.conjExponent hp') le_rfl
    (ae_of_all _ fun _ => DiffusionTest.zero _ _ _)

end ShearRegularity

end JabinWang
