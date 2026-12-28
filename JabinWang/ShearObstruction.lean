import JabinWang.ShearTrace
import JabinWang.RandomLabel

/-!
# A concentration obstruction to solving the particle equation
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Concentration
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

/-- At and above the critical sum of the exponents the rescaled
initial pairing has a strictly positive lower bound at every scale. -/
theorem initial_lower (hm : 0 < m) (hb : 0 ≤ b) (hab : (m:ℝ) + 2 ≤ a + b)
    (i : Fin N) {c : ℝ} (hc : 0 < c) {p : State N m → ℝ} (hi : Integrable p (base N m))
    (hp : ∀ᵐ x ∂base N m, c * power b (observe i x) ≤ p x)
    (hr : 0 < r) (hr' : r ≤ 1) :
    c * weight m ≤ r ^ ((2:ℝ) - a) *
      ∫ x, p x * cutoff m r (observe i x) ∂base N m := by
  let f := fun x : State N m => cutoff m r (observe i x)
  have hφ := cutoff_periodic m hr
  have hf : Measurable f := hφ.1.continuous.measurable.comp (observe i).continuous.measurable
  have hfi : Integrable f (base N m) :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun _ => cutoff_bound hr hr' _)
  have hx : (∫ x, f x ∂base N m) = r ^ m * weight m :=
    (integral_preserving (observe_preserving m i) hφ.1.continuous.measurable).trans
      (cutoff_integral m hr)
  have hpf : Integrable (fun x => p x * f x) (base N m) := by
    simpa only [mul_comm] using hi.bdd_mul hf.aestronglyMeasurable
      ⟨1,fun _ => cutoff_bound hr hr' _⟩
  have hle : c * r ^ (-b) * (r ^ m * weight m) ≤ ∫ x, p x * f x ∂base N m := by
    rw [← hx,← integral_const_mul]
    refine integral_mono_ae (hfi.const_mul _) hpf ?_
    filter_upwards [hp,(observe_preserving m i).quasiMeasurePreserving.ae (radius_pos hm)]
      with x hx' hy
    rcases le_or_gt (r / 4) (radius (observe i x)) with hz | hz
    · simp only [f,cutoff_zero hr hr' hz,mul_zero,le_refl]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hx') (cutoff_nonneg hr hr' _)
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hy (by linarith) (neg_nonpos.mpr hb))
      hc.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hle (rpow_nonneg hr.le _))
  have hpow : 1 ≤ r ^ ((2:ℝ) - a + -b + m) :=
    one_le_rpow_of_pos_of_le_one_of_nonpos hr hr' (by linarith)
  have hl := mul_le_mul_of_nonneg_right hpow (mul_nonneg hc.le (weight_pos m).le)
  rw [one_mul,Real.rpow_add hr,Real.rpow_add hr,Real.rpow_natCast] at hl
  exact hl.trans_eq (by ring)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {g : Cell m → ℝ}

variable {κ : KernelDistribution (m+1)} {η : ℝ → ℝ} {u : Cell m → ℝ}
  {ρ : ℝ → State N m → ℝ} {s : ℝ}

/-- A finite longitudinal current would force the rescaled transverse
mass to vanish. The contradiction includes the equality case. -/
theorem no_equation (hm : 0 < m) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : (m:ℝ) + 2 ≤ a + b)
    (hT : 0 < T) (σ : ℝ) (e : OrthonormalBasis (Fin (m+1)) ℝ E) (hk : Parallel κ)
    (hg : Measurable g) (hd : Dominates g a)
    (hp : ProbabilityData ρ T) (i : Fin N) {c : ℝ} (hc : 0 < c)
    (hi : ∀ᵐ x ∂base N m, c * power b (observe i x) ≤ ρ 0 x) :
    ¬ CompactParticleEquation ρ e (field e g) κ σ T := by
  intro h
  have ht := trace_condition hm ha hT e hk hg hd hp h i
  have hle : c * weight m ≤ 0 := by
    refine ge_of_tendsto ht ?_
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
    exact initial_lower hm hb hab i hc (integrable_of_integral_eq_one hp.initial.2) hi hr.1 hr.2
  exact (mul_pos hc (weight_pos m)).not_ge hle

end

end Shear

end JabinWang
