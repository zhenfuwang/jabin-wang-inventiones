import JabinWang.CenteredFluctuation
import JabinWang.PairEntropy

/-!
# The tensor interaction in (35)

Index the entries of the matrix field and the Hessian ratio by the same
finite set. The integration by parts identity for their contraction supplies
the column cancellation. Row centering supplies the other cancellation.
-/

namespace JabinWang
open MeasureTheory Finset
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {m : ℕ}

/-- Contract the centered matrix with the Hessian ratio and subtract the
centered divergence. -/
noncomputable def tensorKernel (μ : Measure X) (V : Fin m → X → X → ℝ)
    (a : Fin m → X → ℝ) (W : X → X → ℝ) (z y : X) : ℝ :=
  (∑ k, rowFluctuation μ (V k) z y * a k z) - rowFluctuation μ W z y

variable {μ : Measure X} [IsProbabilityMeasure μ] {A B C : ℝ}

/-- Adding a nonnegative constant to an envelope increases its growth rate
by at most that constant on a probability space. -/
theorem LpGrowth.add_const {g : X → ℝ} (hlp : LpGrowth μ g B) (hC : 0 ≤ C) :
    LpGrowth μ (fun z => g z + C) (B + C) := by
  intro n hn
  obtain ⟨hg, hbound⟩ := hlp n hn
  have hc : MemLp (fun _ : X => C) (n : ℝ≥0∞) μ := memLp_const C
  have hn' : 1 ≤ (n : ℝ≥0∞) := by exact_mod_cast hn
  have hs := eLpNorm_add_le hg.1 hc.1 hn'
  have he := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hg.2.ne, hc.2.ne⟩) hs
  rw [ENNReal.toReal_add hg.2.ne hc.2.ne, eLpNorm_const C (one_pos.trans_le hn').ne'
    (NeZero.ne μ), measure_univ, ENNReal.one_rpow, mul_one, toReal_enorm,
    Real.norm_of_nonneg hC] at he
  refine ⟨hg.add hc, he.trans ?_⟩
  rw [mul_add]
  exact add_le_add hbound (le_mul_of_one_le_left hC (by exact_mod_cast hn))

private theorem integrable_of_uniform_bound {f : X → ℝ} (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ B) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all μ fun x => by
    simpa only [Real.norm_eq_abs] using hb x)

/-- The measurability, cancellations and growth bound needed to apply
Theorem 4 to (35). The column identity is the analytic input for (37). -/
theorem tensorKernel_spec {V : Fin m → X → X → ℝ} {a : Fin m → X → ℝ} {W : X → X → ℝ}
    (hV : ∀ k, Measurable (Function.uncurry (V k))) (hB : 0 ≤ B)
    (hb : ∀ k z y, |V k z y| ≤ B)
    (hW : Measurable (Function.uncurry W)) (hC : 0 ≤ C) (hc : ∀ z y, |W z y| ≤ C)
    (ha : ∀ k, Measurable (a k)) (hA : LpGrowth μ (fun z => ∑ k, |a k z|) A)
    (hcol : ∀ y, (∫ z, ∑ k, rowFluctuation μ (V k) z y * a k z ∂μ) =
      ∫ z, rowFluctuation μ W z y ∂μ) :
    Measurable (Function.uncurry (tensorKernel μ V a W)) ∧
      DoubleCentered μ (tensorKernel μ V a W) ∧
      (∀ z, 0 ≤ 2 * B * (∑ k, |a k z|) + 2 * C) ∧
      (∀ z y, |tensorKernel μ V a W z y| ≤ 2 * B * (∑ k, |a k z|) + 2 * C) ∧
      LpGrowth μ (fun z => 2 * B * (∑ k, |a k z|) + 2 * C) (2 * B * A + 2 * C) := by
  have hV' (k : Fin m) := rowFluctuation_spec (μ := μ) (hV k) hB (hb k)
  obtain ⟨hWm, hWb, hWz⟩ := rowFluctuation_spec (μ := μ) hW hC hc
  let F (z y : X) := ∑ k, rowFluctuation μ (V k) z y * a k z
  have hFm : Measurable (Function.uncurry F) :=
    Finset.measurable_sum (f := fun k (p : X × X) => rowFluctuation μ (V k) p.1 p.2 * a k p.1)
      univ fun k _ => (hV' k).1.mul ((ha k).comp measurable_fst)
  have hFb (z y : X) : |F z y| ≤ 2 * B * ∑ k, |a k z| := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((hV' k).2.1 z y) (abs_nonneg _)
  have hG := hA.const_mul (show 0 ≤ 2 * B by positivity)
  refine ⟨hFm.sub hWm, ⟨?_, ?_⟩, fun z => by positivity,
    fun z y => (abs_sub _ _).trans (add_le_add (hFb z y) (hWb z y)),
    hG.add_const (by positivity)⟩
  · intro y
    have hi : Integrable (fun z => F z y) μ := by
      have hgi := (hG 1 le_rfl).1.integrable (by simp)
      refine hgi.mono' hFm.of_uncurry_right.aestronglyMeasurable (ae_of_all μ fun z => ?_)
      simpa only [Real.norm_eq_abs] using hFb z y
    have hj : Integrable (fun z => rowFluctuation μ W z y) μ :=
      integrable_of_uniform_bound hWm.of_uncurry_right fun z => hWb z y
    change (∫ z, F z y - rowFluctuation μ W z y ∂μ) = 0
    rw [integral_sub hi hj, sub_eq_zero]
    exact hcol y
  · intro z
    have hi (k : Fin m) (_ : k ∈ univ) :
        Integrable (fun y => rowFluctuation μ (V k) z y * a k z) μ :=
      (integrable_of_uniform_bound (μ := μ) (hV' k).1.of_uncurry_left
        ((hV' k).2.1 z)).mul_const _
    have hj : Integrable (rowFluctuation μ W z) μ :=
      integrable_of_uniform_bound hWm.of_uncurry_left (hWb z)
    unfold tensorKernel
    rw [integral_sub (integrable_finset_sum univ hi) hj, integral_finset_sum univ hi,
      hWz, sub_zero]
    exact sum_eq_zero fun k _ => by rw [integral_mul_const, (hV' k).2.2, zero_mul]

end JabinWang
