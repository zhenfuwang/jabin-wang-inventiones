import JabinWang.PeriodicSmoothing
import JabinWang.Entropy

/-!
# Weighted convergence from exponential moments

An entropy bound on the density transfers almost-everywhere convergence
to strong convergence in the weighted L¹ space. The exponential moments
only need a uniform integral bound, so no common pointwise envelope for
the smoothed observables is required.
-/

namespace JabinWang
open MeasureTheory Filter
open scoped Topology ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

/-- The part above an integrable cutoff can have an arbitrarily small
integral, uniformly over the sequence. -/
private theorem tendsto_integral_cutoff {u b : ℕ → Ω → ℝ} {B : ℝ}
    (hu : ∀ n, Integrable (u n) ν) (hu₀ : ∀ n z, 0 ≤ u n z)
    (hl : ∀ᵐ z ∂ν, Tendsto (fun n => u n z) atTop (𝓝 0))
    (hb : ∀ n, Integrable (b n) ν) (hb₀ : ∀ n z, 0 ≤ b n z)
    (hB : ∀ n, (∫ z, b n z ∂ν) ≤ B)
    (hcut : ∀ δ : ℝ, 0 < δ → ∃ H : Ω → ℝ, Integrable H ν ∧
      ∀ n, ∀ᵐ z ∂ν, u n z ≤ H z + b n z * δ) :
    Tendsto (fun n => ∫ z, u n z ∂ν) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n =>
    ha.trans_le (integral_nonneg (hu₀ n)), ?_⟩
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ := exists_pos_mul_lt hε B
  obtain ⟨H, hH, hle⟩ := hcut δ hδ
  let v := fun n z => min (u n z) |H z|
  have hv (n) : Integrable (v n) ν := (hu n).inf hH.abs
  have ht : Tendsto (fun n => ∫ z, v n z ∂ν) atTop (𝓝 0) := by
    have ht := tendsto_integral_of_dominated_convergence (F := v) (f := fun _ => (0 : ℝ))
      (fun z => |H z|) (fun n => (hv n).aestronglyMeasurable) hH.abs
      (fun n => ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (le_min (hu₀ n z) (abs_nonneg (H z)))]
        exact min_le_right _ _)
      (hl.mono fun z hz => by
        simpa only [min_eq_left (abs_nonneg (H z))] using hz.min (tendsto_const_nhds (x := |H z|)))
    simpa using ht
  filter_upwards [ht.eventually (gt_mem_nhds (sub_pos.mpr hsmall))] with n hn
  have hi : (∫ z, u n z ∂ν) ≤ ∫ z, v n z + b n z * δ ∂ν := by
    apply integral_mono_ae (hu n) ((hv n).add ((hb n).mul_const δ))
    filter_upwards [hle n] with z hz
    by_cases h : u n z ≤ |H z|
    · simp only [Pi.add_apply, v, min_eq_left h]
      exact le_add_of_nonneg_right (mul_nonneg (hb₀ n z) hδ.le)
    · simp only [Pi.add_apply, v, min_eq_right (le_of_not_ge h)]
      exact hz.trans (add_le_add_right (le_abs_self _) _)
  rw [integral_add (hv n) ((hb n).mul_const δ), integral_mul_const] at hi
  exact hi.trans_lt ((add_le_add_left (mul_le_mul_of_nonneg_right (hB n) hδ.le) _).trans_lt
    (lt_sub_iff_add_lt.mp hn))

/-- The normalization is chosen to give exactly the coefficient δ on
the exponential moment after dividing by the tilt c. -/
private theorem entropy_cutoff {x c δ : ℝ} (hx : 0 ≤ x) (hc : 0 < c) (hδ : 0 < δ) (y : ℝ) :
    |x * y| ≤ (x * Real.log x + x * (Real.log (δ * c)⁻¹ - 1)) / c +
      Real.exp (c * |y|) * δ := by
  have h := mul_le_entropy_exp hx (c * |y|) (inv_pos.mpr (mul_pos hδ hc))
  rw [div_inv_eq_mul] at h
  apply (mul_le_mul_iff_right₀ hc).mp
  rw [mul_add, mul_div_cancel₀ _ hc.ne', abs_mul, abs_of_nonneg hx]
  convert h using 1 <;> ring

/-- Almost-everywhere convergence with uniform exponential moments implies
L¹ convergence for any integrable weight of finite entropy. -/
theorem entropy_weighted_limit {ρ f : Ω → ℝ} {g : ℕ → Ω → ℝ} {c C : ℝ}
    (hρ : ∀ᵐ z ∂ν, 0 ≤ ρ z) (hi : Integrable ρ ν)
    (he : Integrable (fun z => ρ z * Real.log (ρ z)) ν)
    (hg : ∀ n, AEMeasurable (g n) ν) (hf : AEMeasurable f ν)
    (hlim : ∀ᵐ z ∂ν, Tendsto (fun n => g n z) atTop (𝓝 (f z))) (hc : 0 < c)
    (hgexp : ∀ n, Integrable (fun z => Real.exp (c * |g n z|)) ν)
    (hfexp : Integrable (fun z => Real.exp (c * |f z|)) ν)
    (hC : ∀ n, (∫ z, Real.exp (c * |g n z|) ∂ν) ≤ C) :
    LpApproximation (ν.withDensity fun z => ENNReal.ofReal (ρ z)) 1 g f := by
  let A := fun (δ : ℝ) z =>
    (ρ z * Real.log (ρ z) + ρ z * (Real.log (δ * c)⁻¹ - 1)) / c
  have hA (δ) : Integrable (A δ) ν :=
    (he.add (hi.mul_const (Real.log (δ * c)⁻¹ - 1))).div_const c
  have hprod {a : Ω → ℝ} (ha : AEMeasurable a ν)
      (hae : Integrable (fun z => Real.exp (c * |a z|)) ν) :
      Integrable (fun z => ρ z * a z) ν := by
    refine ((hA 1).add (hae.mul_const 1)).mono' (hi.aemeasurable.mul ha).aestronglyMeasurable ?_
    filter_upwards [hρ] with z hz
    rw [Real.norm_eq_abs]
    exact entropy_cutoff hz hc zero_lt_one _
  have hfin : ∀ᵐ z ∂ν, ENNReal.ofReal (ρ z) < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hmem {a : Ω → ℝ} (ha : Integrable (fun z => ρ z * a z) ν) :
      MemLp a 1 (ν.withDensity fun z => ENNReal.ofReal (ρ z)) := by
    rw [memLp_one_iff_integrable,
      integrable_withDensity_iff_integrable_smul₀' hi.aemeasurable.ennreal_ofReal hfin]
    apply ha.congr
    filter_upwards [hρ] with z hz
    rw [ENNReal.toReal_ofReal hz, smul_eq_mul]
  have hf' := hprod hf hfexp
  have hg' (n) := hprod (hg n) (hgexp n)
  refine ⟨fun n => hmem (hg' n), hmem hf', ?_⟩
  let u := fun n z => |ρ z * g n z - ρ z * f z|
  let b := fun n z => Real.exp (c * |g n z|) + Real.exp (c * |f z|)
  have ht : Tendsto (fun n => ∫ z, u n z ∂ν) atTop (𝓝 0) := by
    refine tendsto_integral_cutoff (u := u) (b := b)
      (B := C + ∫ z, Real.exp (c * |f z|) ∂ν)
      (fun n => ((hg' n).sub hf').abs) (fun _ _ => abs_nonneg _) ?_
      (fun n => (hgexp n).add hfexp) (fun n z => by unfold b; positivity) ?_ ?_
    · filter_upwards [hlim] with z hz
      simpa only [sub_self, abs_zero] using ((hz.const_mul (ρ z)).sub_const (ρ z * f z)).abs
    · intro n
      unfold b
      rw [integral_add (hgexp n) hfexp]
      exact add_le_add_right (hC n) _
    · intro δ hδ
      refine ⟨_, (hA δ).add (hA δ), fun n => ?_⟩
      filter_upwards [hρ] with z hz
      simp only [u, b, A, Pi.add_apply, add_mul]
      exact (abs_sub _ _).trans (by
        linarith only [entropy_cutoff hz hc hδ (g n z), entropy_cutoff hz hc hδ (f z)])
  have ht' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  rw [ENNReal.ofReal_zero] at ht'
  refine ht'.congr' (Eventually.of_forall fun n => ?_)
  have hsub := memLp_one_iff_integrable.mp ((hmem (hg' n)).sub (hmem hf'))
  dsimp only
  rw [Function.comp_apply, eLpNorm_one_eq_lintegral_enorm,
    ← ofReal_integral_norm_eq_lintegral_enorm hsub,
    integral_withDensity_eq_integral_toReal_smul₀ hi.aemeasurable.ennreal_ofReal hfin]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hρ] with z hz
  simp only [u, Pi.sub_apply, ← mul_sub, abs_mul, abs_of_nonneg hz,
    ENNReal.toReal_ofReal hz, smul_eq_mul, Real.norm_eq_abs]

end JabinWang
