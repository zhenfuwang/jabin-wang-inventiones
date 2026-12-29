import JabinWang.JFA.UniformChaos
import JabinWang.EmpiricalTrace
import JabinWang.JFA.Drifts

/-!
# Empirical measures of the kinetic system

We transfer the empirical estimate to arbitrary σ-finite phase volumes,
allowing vacuum in the reference law. The estimate is uniform over all
deterministic bounded tests. It does not require exchangeability.
-/

namespace JabinWang.JFA
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {Z : Type*} [MeasurableSpace Z] {m : Measure Z} [SigmaFinite m]
  {N : ℕ} {p : (Fin N → Z) → ℝ} {q φ : Z → ℝ}

theorem dominated_of_particleKL (hp : Density (iid m N) p) (hq : Density m q)
    (hf : particleKL m p q ≠ ∞) :
    DominatedDensities (iid m N) p (productDensity N q) :=
  dominated_of_finite hp (hq.tensor N) (finite_of_particleKL hf)

theorem empirical_likelihood (hq : Density m q)
    (h : DominatedDensities (iid m N) p (productDensity N q)) :
    empiricalMSE m p q φ =
      empiricalMSE (lawOfDensity m q) (likelihood p q) (fun _ => 1) φ := by
  have h1 : lawOfDensity (lawOfDensity m q) (fun _ => 1) = lawOfDensity m q := by
    simp [lawOfDensity]
  unfold empiricalMSE
  rw [h1,← h.ratio_pair]
  rw [hq.tensor_law]
  rfl

/-- The mean square constant comes from the sub-Gaussian bound for
independent samples in Proposition 3 of the Inventiones paper. -/
theorem empirical_bound (hn : 0 < N) (hp : Density (iid m N) p) (hq : Density m q) :
    empiricalRisk m p q ≤ 4 * (particleKL m p q + ENNReal.ofReal (log √2 / N)) := by
  by_cases hf : particleKL m p q = ∞
  · simp [hf]
  haveI := hq.probability
  have hd := dominated_of_particleKL hp hq hf
  have ha := hd.ratio_nonneg
  have hb := hd.ratio_mass
  rw [hq.tensor_law] at ha hb
  rw [likelihood_kl hq hd]
  refine le_trans ?_ (empiricalRisk_le hn ha hb (fun _ => one_pos)
    measurable_const (by simp))
  refine iSup_le fun f => ?_
  rw [empirical_likelihood hq hd]
  exact empiricalMSE_le_risk f.property.1 f.property.2

def uniformRisk (m : Measure Z) {N : ℕ} (p : ℝ → (Fin N → Z) → ℝ)
    (q : ℝ → Z → ℝ) (T : ℝ) :=
  ⨆ t ∈ Icc 0 T, empiricalRisk m (p t) (q t)

section Limit

variable {T : ℝ} {P : ∀ N : ℕ, ℝ → (Fin N → Z) → ℝ} {Q : ℝ → Z → ℝ}

/-- Uniformity in the time and in the choice of the deterministic test
is outside the expectation over the particle system. -/
theorem Chaos.empirical (h : Chaos m P Q T)
    (hp : ∀ᶠ N in atTop, ∀ t ∈ Icc 0 T, Density (iid m N) (P N t))
    (hq : ∀ t ∈ Icc 0 T, Density m (Q t)) :
    Tendsto (fun N => uniformRisk m (P N) Q T) atTop (𝓝 0) := by
  have hi : Tendsto (fun N : ℕ => log √2 / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl := ENNReal.Tendsto.const_mul (a := 4) (h.relative.add (ENNReal.tendsto_ofReal hi))
    (Or.inr (by norm_num))
  simp only [ENNReal.ofReal_zero, add_zero, mul_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => zero_le _) ?_
  filter_upwards [hp,eventually_gt_atTop 0] with N hN hn
  refine iSup₂_le fun t ht => (empirical_bound hn (hN t ht) (hq t ht)).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add (le_iSup₂_of_le t ht le_rfl) le_rfl) (zero_le _)

end Limit
end
end JabinWang.JFA
