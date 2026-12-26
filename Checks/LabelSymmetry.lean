import Checks.TerminalSlice
import JabinWang.MarginalKL

/-!
# Why an arbitrary labeled marginal need not satisfy (12)

Bias one designated particle and keep all other particles uniform.
The joint relative entropy per particle is 2/N, whereas the first
marginal has entropy 2. This example concerns the static inequality.
-/

namespace JabinWang.Checks
open MeasureTheory Set
open scoped ENNReal

variable {N : ℕ}

noncomputable def biasedParticle (i : Fin N) (x : Fin N → Cell 2) : ℝ := strip (x i)

def singleLabel (i : Fin N) : Fin 1 ↪ Fin N := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩

theorem biasedParticle_mass (i : Fin N) :
    (∫ x, biasedParticle i x ∂Measure.pi fun _ => torusVolume 2) = 1 := by
  have he := measurePreserving_eval (fun _ : Fin N => torusVolume 2) i
  refine Eq.trans ?_ strip_mass
  exact (integral_map_of_stronglyMeasurable he.measurable strip_measurable.stronglyMeasurable).symm.trans
    (by rw [he.map_eq])

theorem biasedParticle_kl (i : Fin N) :
    particleKL (torusVolume 2) (biasedParticle i) (fun _ => 1) = ENNReal.ofReal (2 / N) := by
  have hN := (Nat.zero_le _).trans_lt i.isLt
  have hm := biasedParticle_mass i
  have he (x : Fin N → Cell 2) : biasedParticle i x * Real.log (biasedParticle i x) =
      biasedParticle i x * 2 := by
    unfold biasedParticle strip
    by_cases h : x i 1 ∈ Ico 0 (Real.exp (-2))
    · simp [h]
    · simp [h]
  obtain ⟨hf, hkl⟩ := particleKL_formula (p := biasedParticle i) hN (ae_of_all _ fun x => strip_nonneg (x i)) hm
    (a := fun _ => 1) (ae_of_all _ fun _ => one_pos) (by simp)
  have hfin : particleKL (torusVolume 2) (biasedParticle i) (fun _ => 1) ≠ ∞ := by
    apply hf.mpr
    simp only [productDensity, Finset.prod_const_one, div_one, he]
    exact (integrable_of_integral_eq_one hm).mul_const 2
  rw [← ENNReal.ofReal_toReal hfin, hkl]
  simp only [particleEntropy, normalizedRelativeEntropy, productDensity,
    Finset.prod_const_one, div_one, he, integral_mul_const, hm, one_mul]

theorem biasedParticle_marginal (i : Fin N) :
    marginalDensity (torusVolume 2) (singleLabel i) (biasedParticle i) = productDensity 1 strip := by
  funext y
  have he (z : {l // l ∉ Set.range (singleLabel i)} → Cell 2) :
      biasedParticle i ((splitParticles (singleLabel i)).symm (y, z)) = strip (y 0) :=
    congrArg strip (congrFun (splitParticles_symm (singleLabel i) y z) 0)
  simp [marginalDensity, he, productDensity]

theorem labeled_marginal_exceeds_joint (hN : 1 < N) (i : Fin N) :
    let p := biasedParticle i
    let r := fun _ : Cell 2 => (1 : ℝ)
    let μ := torusVolume 2
    Measurable p ∧ (∀ x, 0 ≤ p x) ∧ (∫ x, p x ∂Measure.pi fun _ => μ) = 1 ∧
    particleKL μ p r < particleKL μ (marginalDensity μ (singleLabel i) p) r ∧
    ¬ ExchangeableDensity μ p := by
  intro p r μ
  have hp : Measurable p := strip_measurable.comp (measurable_pi_apply i)
  have hn (x) : 0 ≤ p x := strip_nonneg _
  have hm := biasedParticle_mass i
  have hh : particleKL μ p r < particleKL μ (marginalDensity μ (singleLabel i) p) r := by
    dsimp only [p, r, μ]
    rw [biasedParticle_kl, biasedParticle_marginal, strip_entropy one_pos]
    have hlt : (2 : ℝ) / N < 2 := div_lt_self (by norm_num) (by exact_mod_cast hN)
    simpa using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2)).mpr hlt
  exact ⟨hp, hn, hm, hh, fun hs => hh.not_ge (hs.marginalKL_le one_pos (singleLabel i)
    (ae_of_all _ hn) hm hp (fun _ => one_pos) measurable_const (by simp [r, μ]))⟩

end JabinWang.Checks
