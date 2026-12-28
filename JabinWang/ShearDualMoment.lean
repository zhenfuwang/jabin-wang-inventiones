import JabinWang.ShearTransverse
import JabinWang.TorusWeakProduct
import JabinWang.TestGradient

/-!
# Dual tests for the speed of a signed shear
-/

namespace JabinWang

open MeasureTheory Filter Set Waves
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace ShearRegularity

variable {d : ℕ} {i : Fin d} {a b c B C M L T σ t p q : ℝ}
  {f g v z : Cell d → ℝ} {r : ℝ → Cell d → ℝ}

/-- The error in the initial mode costs one copy of the absolute pairing. -/
noncomputable def pairing (f z : Cell d → ℝ) : ℝ :=
  2 * (∫ x, f x * z x ∂torusVolume d) - ∫ x, |f x * z x| ∂torusVolume d

noncomputable def moment (p : ℝ) (f : Cell d → ℝ) : ℝ :=
  (∫ x, ‖f x‖ ^ p ∂torusVolume d) ^ p⁻¹

theorem moment_nonneg (p : ℝ) (f : Cell d → ℝ) : 0 ≤ moment p f :=
  Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _

theorem moment_eq (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) (torusVolume d)) :
    moment p f = (eLpNorm f (ENNReal.ofReal p) (torusVolume d)).toReal := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]
  exact (ENNReal.toReal_ofReal (moment_nonneg p f)).symm

theorem holder (hpq : p.HolderConjugate q) (hf : MemLp f (ENNReal.ofReal p) (torusVolume d))
    (hb : (eLpNorm f (ENNReal.ofReal p) (torusVolume d)).toReal ≤ M)
    (hz : PeriodicTest z) (i : Fin d) :
    |∫ x, f x * (sine i x * z x) ∂torusVolume d| ≤ M * moment q z := by
  let ψ := fun x => sine i x * z x
  have hi := ((sine_test i).product hz).memLp (ENNReal.ofReal q)
  have hi' := hz.memLp (ENNReal.ofReal q)
  have hm : moment q ψ ≤ moment q z := by
    rw [moment_eq hpq.symm.pos hi, moment_eq hpq.symm.pos hi']
    apply ENNReal.toReal_mono hi'.eLpNorm_ne_top
    refine eLpNorm_mono fun x => ?_
    rw [norm_mul, Real.norm_eq_abs (sine i x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (sine_bound i x)
  have he := integral_mul_norm_le_Lp_mul_Lq hpq hf hi
  simp only [one_div] at he
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul (f _)]
  rw [← moment_eq hpq.pos hf] at hb
  exact he.trans (mul_le_mul hb hm (moment_nonneg q ψ) ((moment_nonneg p f).trans hb))

/-- Transverse mollification preserves every horizontal translation. -/
theorem extend (hq : 0 < q) (hi : Integrable f (torusVolume d))
    (h : ∀ z, PeriodicTest z → Transverse i z → pairing f z ≤ B * moment q z)
    (ht : Transverse i g) (hg : Measurable g)
    (hu : ∀ b : Fin d → ℤ, Function.Periodic g (fun j => (b j : ℝ)))
    (hb : ∀ x, ‖g x‖ ≤ C) : pairing f g ≤ B * moment q g := by
  have gl := periodic_locallyIntegrable hu
    (Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ hb))
  have hc := (norm_nonneg _).trans (hb 0)
  let z := smoothSeq volume g
  have hz (n) : PeriodicTest (z n) :=
    ⟨smoothSeq_smooth gl n, fun b => smoothSeq_periodic (hu b) n⟩
  have ha : ∀ᵐ x ∂torusVolume d, Tendsto (fun n => z n x) atTop (𝓝 (g x)) :=
    ae_restrict_of_ae (smoothSeq_ae gl)
  have he : Tendsto (fun n => ∫ x, |f x * z n x| ∂torusVolume d) atTop
      (𝓝 (∫ x, |f x * g x| ∂torusVolume d)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ * C)
      (fun n => ((hz n).integrable_mul_right hi).abs.1) (hi.norm.mul_const _) (fun n => ?_)
      (ha.mono fun _ hx => (hx.const_mul _).abs)
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_abs, ← Real.norm_eq_abs, norm_mul]
      exact mul_le_mul_of_nonneg_left (smoothSeq_bound hb n x) (norm_nonneg _)
  have hm : Tendsto (fun n => ∫ x, ‖z n x‖ ^ q ∂torusVolume d) atTop
      (𝓝 (∫ x, ‖g x‖ ^ q ∂torusVolume d)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C ^ q)
      (fun n => (((hz n).1.continuous.measurable.norm).pow_const q).aestronglyMeasurable)
      (integrable_const _) (fun n => ?_) (ha.mono fun _ hx =>
        hx.norm.rpow_const (Or.inr hq.le))
    exact ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (smoothSeq_bound hb n x) hq.le
  have hl := smooth_pair_of_bound hi gl hc (ae_of_all _ hb)
  exact le_of_tendsto_of_tendsto' ((hl.const_mul 2).sub he)
    ((hm.rpow_const (Or.inr (inv_nonneg.mpr hq.le))).const_mul B) fun n =>
      h _ (hz n) fun s => smoothSeq_periodic (ht s) n

end ShearRegularity

end JabinWang
