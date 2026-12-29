import JabinWang.JFA.MarginalEntropy
import JabinWang.RandomLabel

/-!
# Two elementary families illustrating the role of the quantifiers

We work relative to a probability measure, so the tensor reference has
constant density one. The first family places a bias on a specified
label. The second biases all labels together with probability 1/(N+1).
-/

namespace JabinWang.JFA.Examples
open MeasureTheory Set Filter Real
open scoped ENNReal Topology
noncomputable section

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {g : Z → ℝ}

theorem unit_density (μ : Measure Z) [IsProbabilityMeasure μ] : Density μ (fun _ => 1) :=
  ⟨measurable_const,fun _ => zero_le_one,by simp⟩

theorem unit_kl {N : ℕ} {p : (Fin N → Z) → ℝ} (hn : 0 < N)
    (hf : FiniteEntropyDensity (iid μ N) p) :
    particleKL μ p (fun _ => 1) ≠ ∞ ∧
      (particleKL μ p (fun _ => 1)).toReal = normalizedEntropy N (iid μ N) p := by
  have he : productDensity N (fun _ : Z => (1 : ℝ)) = fun _ => 1 := by
    funext x
    simp [productDensity]
  rw [particleKL,he]
  change absoluteKL (iid μ N) p / N ≠ ∞ ∧ _
  have h := absoluteKL_formula hf.nonneg hf.mass
  refine ⟨ENNReal.div_ne_top (h.1.mpr hf.finite) (by exact_mod_cast hn.ne'),?_⟩
  change (absoluteKL (iid μ N) p / N).toReal = _
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast,h.2]
  rfl

def mix (a : ℝ) (g : Z → ℝ) (z : Z) := 1 - a + a * g z

theorem mix_density (hg : Density μ g) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    Density μ (mix a g) := by
  refine ⟨measurable_const.add (hg.measurable.const_mul _),
    fun z => add_nonneg (sub_nonneg.mpr ha.2) (mul_nonneg ha.1 (hg.nonneg z)),?_⟩
  unfold mix
  rw [integral_add (integrable_const _) (hg.integrable.const_mul a),integral_const_mul,hg.mass]
  simp

theorem mix_entropy (hg : Density μ g) (hf : FiniteEntropyDensity μ g)
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    FiniteEntropyDensity μ (mix a g) ∧
      (∫ z, mix a g z * log (mix a g z) ∂μ) ≤ a * (∫ z, g z * log (g z) ∂μ) := by
  have hp := mix_density hg ha
  have hb (z : Z) : mix a g z * log (mix a g z) ≤ a * (g z * log (g z)) := by
    have hm := convexOn_mul_log.2 (show (1 : ℝ) ∈ Ici 0 from mem_Ici.mpr zero_le_one)
      (show g z ∈ Ici 0 from hg.nonneg z) (sub_nonneg.mpr ha.2) ha.1 (sub_add_cancel 1 a)
    simpa only [mix,smul_eq_mul,mul_one,log_one,mul_zero,zero_add] using hm
  have hi := hf.finite.const_mul a
  have hv : Integrable (fun z => mix a g z * log (mix a g z)) μ := by
    refine (hi.norm.add (integrable_const (1 : ℝ))).mono'
      (hp.measurable.mul hp.measurable.log).aestronglyMeasurable ?_
    filter_upwards with z
    have ht := mul_le_entropy_exp (hp.nonneg z) 0 zero_lt_one
    simp only [log_one,exp_zero,div_one] at ht
    simp only [Pi.add_apply,norm_eq_abs]
    have h := hb z
    generalize a * (g z * log (g z)) = b at h ⊢
    exact abs_le.mpr ⟨by linarith [abs_nonneg b,hp.nonneg z],
      by linarith [le_abs_self b]⟩
  exact ⟨⟨hp.ae_nonneg,hp.mass,hv⟩,(integral_mono hv hi hb).trans_eq (integral_const_mul _ _)⟩

def chance (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

theorem chance_mem (n : ℕ) : chance n ∈ Icc (0 : ℝ) 1 := by
  unfold chance
  exact ⟨by positivity,div_le_self zero_le_one (by simp)⟩

def rare (g : Z → ℝ) (n : ℕ) := mix (chance n) (productDensity n g)

theorem rare_density (hg : Density μ g) (n : ℕ) : Density (iid μ n) (rare g n) :=
  mix_density (hg.tensor n) (chance_mem n)

theorem rare_symmetric (μ : Measure Z) (g : Z → ℝ) (n : ℕ) :
    ExchangeableDensity μ (rare g n) := by
  intro e
  filter_upwards [productDensity_exchangeable μ g n e] with z hz
  exact congrArg (fun u => 1 - chance n + chance n * u) hz

theorem chance_limit : Tendsto chance atTop (𝓝 0) := by
  exact tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

theorem rare_entropy (hg : Density μ g) (hf : FiniteEntropyDensity μ g) :
    Tendsto (fun n => particleKL μ (rare g n) (fun _ => 1)) atTop (𝓝 0) := by
  have hl := ENNReal.tendsto_ofReal (chance_limit.mul_const (absoluteKL μ g).toReal)
  rw [zero_mul,ENNReal.ofReal_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => zero_le _) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨hp,he⟩ := hf.iid hg.nonneg hg.measurable hn
  obtain ⟨hd,hb⟩ := mix_entropy (hg.tensor n) hp (chance_mem n)
  obtain ⟨hs,ht⟩ := unit_kl hn hd
  change particleKL μ (mix _ _) _ ≤ _
  rw [← ENNReal.ofReal_toReal hs,ht,← he,normalizedEntropy,normalizedEntropy,← mul_div_assoc]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hb (Nat.cast_nonneg _))

end
end JabinWang.JFA.Examples
