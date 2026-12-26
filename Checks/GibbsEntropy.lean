import Checks.GibbsDensity
import JabinWang.ParticleKL
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# An inverse particle count bound for Gibbs entropies

For centered potentials the expected energy under the product of uniform
laws is the diagonal value. Jensen's inequality therefore controls the
partition function by a constant independent of the particle count.
-/

namespace JabinWang.Checks.PairPotential
open MeasureTheory Set Finset
open scoped ENNReal

variable {N d : ℕ} {W : Cell d → ℝ}

theorem pair_mean (h : PairPotential W) (hW : ∫ x, W x ∂torusVolume d = 0)
    {i j : Fin N} (hne : j ≠ i) :
    (∫ x : Fin N → Cell d, W (x i - x j) ∂Measure.pi fun _ => torusVolume d) = 0 := by
  let F := fun z : Cell d × Cell d => W (z.1 - z.2)
  have hm : Measurable F := h.test.1.continuous.measurable.comp (measurable_fst.sub measurable_snd)
  have hp := measurePreserving_pair (torusVolume d) hne
  have hi : Integrable F ((torusVolume d).prod (torusVolume d)) := by
    obtain ⟨B, hb⟩ := h.test.bounded
    exact Integrable.mono' (integrable_const B) hm.aestronglyMeasurable
      (ae_of_all _ fun _ => hb _)
  refine (integral_map_of_stronglyMeasurable hp.measurable hm.stronglyMeasurable).symm.trans ?_
  rw [hp.map_eq, integral_prod _ hi]
  simp only [F, integral_cell_sub h.test.2, hW, integral_zero]

theorem energy_mean (h : PairPotential W) (hW : ∫ x, W x ∂torusVolume d = 0)
    (hN : 0 < N) :
    (∫ x : Fin N → Cell d, gibbsEnergy W x ∂Measure.pi fun _ => torusVolume d) = W 0 := by
  have hi (i j : Fin N) := joint_integrable (h.pair_test i j)
  have he (i j : Fin N) : (∫ x : Fin N → Cell d, W (x i - x j)
      ∂Measure.pi fun _ => torusVolume d) = if j = i then W 0 else 0 := by
    split
    · subst j
      simp
    · exact h.pair_mean hW (by assumption)
  unfold gibbsEnergy
  rw [integral_div, integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => hi i j)]
  simp_rw [fun i => integral_finset_sum univ (fun j _ => hi i j), he]
  simp [mul_div_cancel_left₀, hN.ne']

theorem partition_lower (h : PairPotential W) (hW : ∫ x, W x ∂torusVolume d = 0)
    (hN : 0 < N) : Real.exp (W 0) ≤ partition W N := by
  rw [← h.energy_mean hW hN]
  exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ => trivial) (joint_integrable (h.energy_test N))
    (joint_integrable (h.weight_test N))

theorem entropy_bound (h : PairPotential W) (hW : ∫ x, W x ∂torusVolume d = 0)
    (hN : 0 < N) (hE : ∀ x : Fin N → Cell d, gibbsEnergy W x ≤ 0) :
    particleKL (torusVolume d) (gibbsDensity (N := N) W) (fun _ => 1) ≤
      ENNReal.ofReal (-(W 0) / N) := by
  have hp := h.density N
  have hZ : W 0 ≤ Real.log (partition W N) := by
    simpa using Real.log_le_log (Real.exp_pos _) (h.partition_lower hW hN)
  have hl (x : Fin N → Cell d) : Real.log (gibbsDensity W x) ≤ -(W 0) := by
    rw [gibbsDensity, Real.log_mul (Real.exp_pos _).ne' (inv_pos.mpr (h.partition_pos N)).ne',
      Real.log_exp, Real.log_inv]
    exact (add_le_add (hE x) (neg_le_neg hZ)).trans_eq (zero_add _)
  have hb := integral_mono hp.entropy ((integrable_of_integral_eq_one hp.mass).mul_const (-(W 0)))
    (fun x => mul_le_mul_of_nonneg_left (hl x) (hp.positive x).le)
  rw [integral_mul_const, hp.mass, one_mul] at hb
  obtain ⟨hf, he⟩ := particleKL_formula hN (ae_of_all _ fun x => (hp.positive x).le)
    hp.mass (a := fun _ => 1) (ae_of_all _ fun _ => one_pos) (by simp)
  rw [← ENNReal.ofReal_toReal (hf.mpr (by simpa [productDensity] using hp.entropy)), he]
  apply ENNReal.ofReal_le_ofReal
  simpa [particleEntropy, normalizedRelativeEntropy, productDensity] using
    div_le_div_of_nonneg_right hb (Nat.cast_nonneg N : 0 ≤ (N : ℝ))

end JabinWang.Checks.PairPotential
