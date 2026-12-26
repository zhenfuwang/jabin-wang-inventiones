import JabinWang.WeakTesting
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Dominated convergence for weak test data

An envelope in the target space suffices for strong convergence of the
traces and derivatives. The measure can be any particle marginal.
Convergence of the gradient follows by assembling its scalar coordinates.
-/

namespace JabinWang.LpApproximation
open MeasureTheory Filter Finset
open scoped ENNReal Topology

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  {μ : Measure Ω} {p : ℝ≥0∞}

/-- Pointwise convergence with an `Lᵖ` majorant gives strong convergence
for every positive, finite exponent. No finite mass assumption is needed. -/
theorem of_dominated {g : ℕ → Ω → E} {f : Ω → E} {b : Ω → ℝ}
    (hp : p ≠ 0) (hp' : p ≠ ∞) (hg : ∀ n, AEStronglyMeasurable (g n) μ)
    (hb : MemLp b p μ) (hbound : ∀ n, ∀ᵐ x ∂μ, ‖g n x‖ ≤ b x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 (f x))) :
    LpApproximation μ p g f := by
  have hf := aestronglyMeasurable_of_tendsto_ae _ hg hlim
  have hfb : ∀ᵐ x ∂μ, ‖f x‖ ≤ b x := by
    filter_upwards [hlim, ae_all_iff.mpr hbound] with x hx hbx
    exact le_of_tendsto hx.norm (Eventually.of_forall hbx)
  refine ⟨fun n => hb.mono' (hg n) (hbound n), hb.mono' hf hfb, ?_⟩
  have hpos := ENNReal.toReal_pos hp hp'
  have hconv : Tendsto (fun n => ∫⁻ x, ‖g n x - f x‖ₑ ^ p.toReal ∂μ) atTop (𝓝 0) := by
    have hfin := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp hp' (hb.add hb).2
    rw [← lintegral_zero (μ := μ)]
    refine tendsto_lintegral_of_dominated_convergence' (μ := μ)
      (F := fun n x => ‖g n x - f x‖ₑ ^ p.toReal) (f := fun _ => 0)
      (fun x => ‖(b + b) x‖ₑ ^ p.toReal)
      (fun n => ((hg n).sub hf).enorm.pow_const _) ?_ hfin.ne ?_
    · intro n
      filter_upwards [hbound n, hfb] with x hx hfx
      apply ENNReal.rpow_le_rpow _ hpos.le
      rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal
        ((norm_sub_le _ _).trans ((add_le_add hx hfx).trans (le_abs_self _)))
    · filter_upwards [hlim] with x hx
      have hsub : Tendsto (fun n => g n x - f x) atTop (𝓝 (f x - f x)) :=
        hx.sub tendsto_const_nhds
      have he : Tendsto (fun n => ‖g n x - f x‖ₑ) atTop (𝓝 ‖f x - f x‖ₑ) :=
        (continuous_enorm.tendsto _).comp hsub
      simpa only [sub_self, enorm_zero, ENNReal.zero_rpow_of_pos hpos] using
        he.ennrpow_const p.toReal
  simp only [eLpNorm_eq_lintegral_rpow_enorm hp hp', Pi.sub_apply]
  simpa only [ENNReal.zero_rpow_of_pos (one_div_pos.mpr hpos)] using
    hconv.ennrpow_const (1 / p.toReal)

/-- Addition of two strongly convergent sequences in a normed `Lᵖ` space. -/
theorem add {g h : ℕ → Ω → E} {a b : Ω → E} (hp : 1 ≤ p)
    (hg : LpApproximation μ p g a) (hh : LpApproximation μ p h b) :
    LpApproximation μ p (fun n => g n + h n) (a + b) := by
  refine ⟨fun n => (hg.terms n).add (hh.terms n), hg.limit.add hh.limit, ?_⟩
  have hlim := hg.converges.add hh.converges
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le _) (fun n => ?_)
  rw [add_sub_add_comm]
  exact eLpNorm_add_le ((hg.terms n).sub hg.limit).1 ((hh.terms n).sub hh.limit).1 hp

variable [NormedSpace ℝ E]

/-- Multiply a convergent sequence of scalar functions by a fixed direction. -/
theorem smul_const {g : ℕ → Ω → ℝ} {a : Ω → ℝ}
    (hg : LpApproximation μ p g a) (e : E) :
    LpApproximation μ p (fun n x => g n x • e) (fun x => a x • e) := by
  have he : MemLp (fun _ : Ω => e) ∞ μ := memLp_top_const _
  refine ⟨fun n => he.smul (hg.terms n), he.smul hg.limit, ?_⟩
  have hlim := ENNReal.Tendsto.mul_const hg.converges (Or.inr he.eLpNorm_ne_top)
  rw [zero_mul] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le _) (fun n => ?_)
  change eLpNorm (g n • (fun _ : Ω => e) - a • (fun _ : Ω => e)) p μ ≤ _
  rw [← sub_smul]
  exact eLpNorm_smul_le_eLpNorm_mul_eLpNorm_top p _ ((hg.terms n).sub hg.limit).1

/-- Assemble the gradient from scalar approximations in each coordinate.
The directions need not form an orthonormal basis. -/
theorem sum_smul {ι : Type*} [Fintype ι] {g : ι → ℕ → Ω → ℝ} {f : ι → Ω → ℝ}
    (e : ι → E) (h : ∀ k, LpApproximation μ 2 (g k) (f k)) :
    LpApproximation μ 2 (fun n x => ∑ k, g k n x • e k) (fun x => ∑ k, f k x • e k) := by
  classical
  induction (univ : Finset ι) using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact .const MemLp.zero
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact add (by norm_num) ((h i).smul_const (e i)) ih

end JabinWang.LpApproximation
