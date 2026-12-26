import JabinWang.SobolevFields
import JabinWang.HessianGrowth

/-!
# Derivative bounds for the entropy estimate

A bound on the ratio of the Hessian norm to the exponent has its own
exceptional set of times for each exponent. A countable intersection is
enough for the entropy estimate. The cancellation against the matrix
potential only needs to hold at almost every time.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ} {P Q : ℝ → InteractionFields (Cell d) d}
  {r : ℝ → Cell d → ℝ} {T K M c A : ℝ}

/-- Uniform control of the ratio appearing in the constant of Theorem 1,
stated componentwise on equivalence classes. -/
def HessianSlope (P : ℝ → InteractionFields (Cell d) d) (T A : ℝ) : Prop :=
  ∀ p : ℝ, 1 ≤ p → ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ k,
    MemLp ((P s).hess k) (ENNReal.ofReal p) (torusVolume d) ∧
    (eLpNorm ((P s).hess k) (ENNReal.ofReal p) (torusVolume d)).toReal ≤ p * A

theorem HessianSlope.growth (h : HessianSlope P T A) (hA : 0 ≤ A) :
    ∀ᵐ s ∂volume.restrict (Icc 0 T),
      LpGrowth (torusVolume d) (fun x => ∑ k, |(P s).hess k x|) ((d * d : ℕ) * A) := by
  have hn (n : ℕ) : ∀ᵐ s ∂volume.restrict (Icc 0 T), 1 ≤ n → ∀ k,
      MemLp ((P s).hess k) (n : ℝ≥0∞) (torusVolume d) ∧
      (eLpNorm ((P s).hess k) (n : ℝ≥0∞) (torusVolume d)).toReal ≤ n * A := by
    by_cases hp : 1 ≤ n
    · simpa only [hp, forall_const, ENNReal.ofReal_natCast] using h n (by exact_mod_cast hp)
    · simp [hp]
  filter_upwards [ae_all_iff.mpr hn] with s hs
  exact hessianGrowth_of_components hA (fun k n hn => hs n hn k)

/-- Only the potentials and their weak cancellation are prescribed here.
All bounds on the selected derivatives are proved separately. -/
structure PotentialBounds (P : ℝ → InteractionFields (Cell d) d) (T K : ℝ) : Prop where
  matrix_meas : ∀ s ∈ Icc 0 T, ∀ k, Measurable (Function.uncurry ((P s).V k))
  matrix_bound : ∀ s ∈ Icc 0 T, ∀ k x y, |(P s).V k x y| ≤ K
  vector_meas : ∀ s ∈ Icc 0 T, ∀ j, Measurable (Function.uncurry ((P s).U j))
  vector_bound : ∀ s ∈ Icc 0 T, ∀ j x y, |(P s).U j x y| ≤ K
  column : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ y,
    (∫ x, ∑ k, (P s).V k x y * (P s).hess k x ∂torusVolume d) = 0

/-- Uniform versions of the gradient and Hessian bounds on the entire
closed interval. Only the chosen fields are used at exceptional times. -/
theorem SobolevSlab.boundedFields (h : SobolevSlab r P T c M) (hM : 0 ≤ M)
    (hA : 0 ≤ A) (hH : HessianSlope P T A) (hp : PotentialBounds P T K) :
    ∃ Q, SobolevFields P Q T M ∧ ∀ s ∈ Icc 0 T,
      (Q s).Bounds (torusVolume d) K (sobolevGradientBound d M) ((d * d : ℕ) * A) := by
  obtain ⟨Q, hq, he⟩ := h.fields hM ((hH.growth hA).and hp.column)
  refine ⟨Q, hq, fun s hs => ?_⟩
  have hm (k) : Measurable ((Q s).hess k) := (hq.hess k).comp measurable_prodMk_left
  refine ⟨by rw [hq.matrix]; exact hp.matrix_meas s hs,
    by rw [hq.matrix]; exact hp.matrix_bound s hs,
    by rw [hq.vector]; exact hp.vector_meas s hs,
    by rw [hq.vector]; exact hp.vector_bound s hs,
    hq.gradient_bound s, hm, ?_, ?_⟩
  · intro n hn
    rcases he s with ⟨⟨hg, _⟩, hh⟩ | hz
    · have heq : (fun x => ∑ k, |(Q s).hess k x|) =ᵐ[torusVolume d]
          (fun x => ∑ k, |(P s).hess k x|) := by
        filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr hh)] with x hx
        simp only [hx]
      rw [memLp_congr_ae heq, eLpNorm_congr_ae heq]
      exact hg n hn
    · rw [hz]
      simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero]
      refine ⟨memLp_const _, ?_⟩
      change (eLpNorm (0 : Cell d → ℝ) (n : ℝ≥0∞) (torusVolume d)).toReal ≤ _
      rw [eLpNorm_zero, ENNReal.toReal_zero]
      positivity
  · intro y
    rw [hq.matrix]
    rcases he s with ⟨⟨_, hc⟩, hh⟩ | hz
    · refine Eq.trans (integral_congr_ae ?_) (hc y)
      filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr hh)] with x hx
      simp only [hx]
    · simp [hz]

end JabinWang
