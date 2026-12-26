import JabinWang.Theorem1Closed

/-!
# Uniform constants in Theorem 1

Bound the initial entropy per particle relative to volume by its value
relative to the product law plus the logarithm of the reference size.
This uses the essential size on the open time interval, including when
the initial trace is specified separately. A common bound on the initial
relative entropies then controls the coefficient for every particle count.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {ρ : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {f : Cell d → ℝ} {κ : KernelDistribution d} {σ σN c t G D H : ℝ}

theorem ReferenceVersion.density_le_size (hv : ReferenceVersion r v t c) (ht : 0 < t)
    (hb : FirstOrderBound r (kernelFields 0 0 (canonicalGrad r) (canonicalHess r))
      t (FirstOrder.size r t)) :
    ∀ᵐ x ∂torusVolume d, ∀ s ∈ Icc 0 t, v s x ≤ FirstOrder.size r t := by
  have ha : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ᵐ x ∂torusVolume d, v s x ≤ FirstOrder.size r t :=
    ((hv.bound_iff _).mpr hb).mono fun _ h => h.mono fun _ hx => (le_abs_self _).trans hx.1
  have he := (Measure.ae_ae_comm (p := fun s x => v s x ≤ FirstOrder.size r t)
    (measurableSet_le hv.joint measurable_const)).mp ha
  filter_upwards [he] with x hx
  have hc : ContinuousOn (fun s => v s x) (Icc 0 t) :=
    hv.continuous.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hs => ⟨hs, trivial⟩)
  exact le_of_ae_le_Icc ht hc.lowerSemicontinuousOn continuousOn_const hx

theorem normalizedEntropy_le_particleKL {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [IsProbabilityMeasure ν] {p : (Fin N → X) → ℝ} {a : X → ℝ}
    (hN : 0 < N) (hp : ∀ᵐ x ∂Measure.pi (fun _ => ν), 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi fun _ => ν) = 1)
    (ha : ∀ x, 0 < a x) (hn : ∫ x, a x ∂ν = 1)
    (hb : ∀ᵐ x ∂ν, a x ≤ G)
    (hfin : absoluteKL (Measure.pi fun _ => ν) p ≠ ∞) (hkl : particleKL ν p a ≠ ∞) :
    normalizedEntropy N (Measure.pi fun _ => ν) p ≤
      (particleKL ν p a).toReal + Real.log (max 1 G) := by
  let μ := Measure.pi fun _ : Fin N => ν
  let C := Real.log (max 1 G)
  have hpos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hpair := particleKL_formula hN hp hm (ae_of_all _ ha) hn
  have hbound (i : Fin N) : ∀ᵐ x ∂μ, a (x i) ≤ G :=
    (measurePreserving_eval (fun _ : Fin N => ν) i).quasiMeasurePreserving.ae hb
  have hle := integral_mono_ae ((absoluteKL_formula hp hm).1.mp hfin)
    ((hpair.1.mp hkl).add ((integrable_of_integral_eq_one hm).mul_const (N * C))) (by
      filter_upwards [hp, ae_all_iff.mpr hbound] with x hx hu
      simp only [Pi.add_apply]
      by_cases hz : p x = 0
      · simp [hz]
      have hq : 0 < productDensity N a x := Finset.prod_pos fun i _ => ha (x i)
      have hlog : Real.log (productDensity N a x) ≤ N * C := by
        rw [log_productDensity (fun i => ha (x i))]
        exact (Finset.sum_le_sum fun i _ => Real.log_le_log (ha (x i))
          ((hu i).trans (le_max_right 1 G))).trans_eq (by simp [C])
      rw [Real.log_div hz hq.ne', mul_sub]
      linarith only [mul_le_mul_of_nonneg_left hlog hx])
  simp only [Pi.add_apply] at hle
  rw [integral_add (hpair.1.mp hkl) ((integrable_of_integral_eq_one hm).mul_const (N * C)),
    integral_mul_const, hm, one_mul] at hle
  rw [hpair.2, normalizedEntropy, particleEntropy, normalizedRelativeEntropy]
  exact (div_le_div_of_nonneg_right hle hpos.le).trans_eq (by
    rw [add_div, mul_div_cancel_left₀ _ hpos.ne'])

theorem ReferenceVersion.initial_entropy_le (hv : ReferenceVersion r v t c)
    (ht : 0 < t) (hN : 0 < N) (hρ : ProbabilityData ρ t)
    (hb : FirstOrderBound r (kernelFields 0 0 (canonicalGrad r) (canonicalHess r))
      t (FirstOrder.size r t))
    (hkl : particleKL (torusVolume d) (ρ 0) (r 0) ≠ ∞) :
    normalizedEntropy N (Measure.pi fun _ => torusVolume d) (ρ 0) ≤
      (particleKL (torusVolume d) (ρ 0) (r 0)).toReal + Real.log (max 1 (FirstOrder.size r t)) := by
  have hf := (hv.initial_kl ht.le hN hρ).1.mp hkl
  have hi := left_mem_Icc.mpr ht.le
  have he := particleKL_congr (ae_eq_refl (ρ 0))
    (show v 0 =ᵐ[torusVolume d] r 0 from ae_restrict_of_ae hv.initial)
  rw [← he] at hkl ⊢
  exact normalizedEntropy_le_particleKL hN hρ.initial.1 hρ.initial.2 (hv.pos hi)
    (hv.density 0 hi).2 ((hv.density_le_size ht hb).mono fun _ h => h 0 hi) hf hkl

namespace FirstOrder

/-- A coefficient independent of the particle count and the particle diffusivity.
Here H bounds the initial normalized relative entropy. -/
noncomputable def uniformCoefficient (d : ℕ) (σ H D c G : ℝ) : ℝ :=
  16 * constant d σ (H + Real.log (max 1 G)) D c G

theorem uniformCoefficient_nonneg (hσ : 0 < σ) (hH : 0 ≤ H) (hD : 0 ≤ D) :
    0 ≤ uniformCoefficient d σ H D c G :=
  mul_nonneg (by norm_num : (0 : ℝ) ≤ 16)
    (constant_nonneg hσ (add_nonneg hH (Real.log_nonneg (le_max_left _ _))) hD)

theorem divergenceCost_le (f : Cell d → ℝ) (σ σN : ℝ) :
    divergenceCost σ σN (divergenceSize f) ≤ divergenceSize f := by
  unfold divergenceCost
  split
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

theorem coefficient_le_uniform (hv : ReferenceVersion r v t c)
    (ht : 0 < t) (hN : 0 < N) (hσ : 0 < σ) (hc : 0 < c) (hρ : ProbabilityData ρ t)
    (hb : FirstOrderBound r (kernelFields 0 0 (canonicalGrad r) (canonicalHess r)) t (size r t))
    (hG : size r t ≤ G) (hD : divergenceCost σ σN (divergenceSize f) ≤ D)
    (hH₀ : 0 ≤ H) (hH : particleKL (torusVolume d) (ρ 0) (r 0) ≤ ENNReal.ofReal H) :
    coefficient ρ r f t σ σN c ≤ uniformCoefficient d σ H D c G := by
  have hkl := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hH
  have hu : (particleKL (torusVolume d) (ρ 0) (r 0)).toReal ≤ H := by
    simpa [ENNReal.toReal_ofReal hH₀] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hH
  have hE := (hv.initial_entropy_le ht hN hρ hb hkl).trans
    (add_le_add hu (Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _))
      (max_le_max le_rfl hG)))
  unfold coefficient uniformCoefficient
  refine mul_le_mul_of_nonneg_left ((constant_mono hσ hc
    (show 0 ≤ size r t from firstOrderSize_nonneg _ _ _) hG).trans ?_) (by norm_num)
  unfold constant diffusionConstant
  gcongr

end FirstOrder
end JabinWang
