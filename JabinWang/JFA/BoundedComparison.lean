import JabinWang.JFA.Drifts

/-!
# Stability from regularized log tests and the initial KL divergence
-/

namespace JabinWang.JFA

open MeasureTheory InformationTheory Filter Set
open scoped ENNReal Topology
noncomputable section

variable {Z X V : Type*} [MeasurableSpace Z] [MeasurableSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [SecondCountableTopology V] [CompleteSpace V] {m : Measure Z} {π : Z → X} {K : X → X → V}
  {q : ℝ → Z → ℝ} {S : ℝ → Z → V} {B M δ θ τ σ T t D : ℝ}

omit [MeasurableSpace Z] in
theorem joint_one (q : ℝ → Z → ℝ) : joint oneSite q = q := by
  funext s z
  simp [joint,siteProd,oneSite]

section Vlasov

variable {p : ℝ → Z → ℝ} {U : ℝ → Z → V}

/-- The log test data in the one-particle equation. -/
abbrev VlasovTests (m : Measure Z) (π : Z → X) (K : X → X → V)
    (p q : ℝ → Z → ℝ) (U S : ℝ → Z → V) (σ T : ℝ) :=
  LogTests m oneSite p q (singleScore U)
    (driftGap oneSite (singleScore (meanDrift m π K p)) (meanDrift m π K q)) S σ σ T

/-- Version of Theorem 1 allowing vacuum. The initial KL may be arbitrarily
large. The auxiliary tail bound only enters the floor removal. -/
theorem theorem1_logTests (hK : BoundedForce K M) (hq : Reference m π q S δ θ T)
    (hb : ∀ s ∈ Icc 0 T, ∀ z, q s z ≤ B)
    (hp : Dissipates m p (singleScore U) σ T) (hw : TailControl m m oneSite p T)
    (h : VlasovTests m π K p q U S σ T)
    (h0 : densityKL m (p 0) (q 0) ≠ ∞)
    (ht : t ∈ Icc 0 T) (he : DissipatesAt m p (singleScore U) σ t) :
    LogPair m (p t) (q t) ∧ (densityKL m (p t) (q t)).toReal ≤
      Real.exp (rate M δ θ * t) * (densityKL m (p 0) (q 0)).toReal := by
  have hi := logPair_of_finite hp.initial (hq.density 0 (left_mem_Icc.mpr (ht.1.trans ht.2)))
    hp.finite h0
  have hr := rate_nonneg hK.nonneg hq.positive hq.one_le
  have hM := mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) hK.nonneg
  rw [← joint_one q] at hi
  have hu := bounded_test_stability (t := t) (sites_one m) hq hb hp hi h
    (LossBound.equal hp.nonneg _ _ _ _) hw hM
  have hres : LogPair m (p t) (joint oneSite q t) ∧ entropy m p (joint oneSite q) t + 0 ≤
      Real.exp (rate M δ θ * t) * (entropy m p (joint oneSite q) 0 + 0 + 0) := by
    refine hu ?_ ht he hr ?_
    · filter_upwards [hp.traces,hq.score,ae_restrict_mem measurableSet_Icc] with s hs hS hst
      obtain ⟨h1,h1m⟩ := hK.meanDrift_bound (q := p) hS.1.position hs.density
      obtain ⟨h2,h2m⟩ := hK.meanDrift_bound (q := q) hS.1.position (hq.density s hst)
      exact ⟨fun z _ => (norm_sub_le _ _).trans
        ((add_le_add (h1 z) (h2 z)).trans_eq (two_mul M).symm), fun _ => h1m.sub h2m⟩
    · rw [mean_work_eq, joint_one]
      filter_upwards [hq.score] with s hS
      intro hpair
      haveI : IsProbabilityMeasure (laws m p s) := hpair.left.probability
      haveI : IsProbabilityMeasure (laws m q s) := hpair.right.probability
      have hd : klDiv (laws m p s) (laws m q s) ≠ ∞ := hpair.finite
      rw [add_zero]
      exact (neg_le_abs _).trans (vlasov_interaction hK hS.1 hS.2 hd)
  simpa only [joint_one,add_zero,entropy] using hres

end Vlasov

section Particles

variable [SigmaFinite m] {N : ℕ} {p : ℝ → (Fin N → Z) → ℝ}
  {U : ℝ → (Fin N → Z) → Fin N → V}

/-- The log test data for the N-site Liouville equation. -/
abbrev LiouvilleTests (m : Measure Z) (π : Z → X) (K : X → X → V)
    (p : ℝ → (Fin N → Z) → ℝ) (q : ℝ → Z → ℝ)
    (U : ℝ → (Fin N → Z) → Fin N → V) (S : ℝ → Z → V) (τ σ T : ℝ) :=
  LogTests (iid m N) (fun z i => z i) p q U
    (driftGap (fun z i => z i) (particleDrift π K N) (meanDrift m π K q)) S τ σ T

/-- The finite-particle bound with vacuum allowed and equation tests
only at bounded logarithms. -/
theorem theorem2_logTests (hn : 0 < N) (hK : BoundedForce K M) (hz : ∀ a, K a a = 0)
    (hq : Reference m π q S δ θ T) (hb : ∀ s ∈ Icc 0 T, ∀ z, q s z ≤ B)
    (hp : Dissipates (iid m N) p U τ T)
    (hw : TailControl (iid m N) m (fun z i => z i) p T)
    (h : LiouvilleTests m π K p q U S τ σ T)
    (hd : LossBound (laws (iid m N) p) U (tensorScore N S) τ σ T D)
    (h0 : particleKL m (p 0) (q 0) ≠ ∞)
    (ht : t ∈ Icc 0 T) (he : DissipatesAt (iid m N) p U τ t) :
    LogPair (iid m N) (p t) (productDensity N (q t)) ∧ particleKL m (p t) (q t) ≠ ∞ ∧
    (particleKL m (p t) (q t)).toReal + 2 / N ≤ Real.exp (rate M δ θ * t) *
      ((particleKL m (p 0) (q 0)).toReal + D / N + 2 / N) := by
  have hi := logPair_of_finite hp.initial
    ((hq.density 0 (left_mem_Icc.mpr (ht.1.trans ht.2))).tensor N)
    hp.finite (finite_of_particleKL h0)
  have hr := rate_nonneg hK.nonneg hq.positive hq.one_le
  have hM := mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) hK.nonneg
  have hu := bounded_test_stability (t := t) (sites_particles m N) hq hb hp hi h hd hw hM
  have hres : LogPair (iid m N) (p t) (productDensity N (q t)) ∧
      entropy (iid m N) p (tensorRef N q) t + 2 ≤ Real.exp (rate M δ θ * t) *
        (entropy (iid m N) p (tensorRef N q) 0 + D + 2) := by
    refine hu ?_ ht he hr (d := 2) ?_
    · filter_upwards [hq.score,ae_restrict_mem measurableSet_Icc] with s hS hst
      obtain ⟨h2,h2m⟩ := hK.meanDrift_bound (q := q) hS.1.position (hq.density s hst)
      refine ⟨fun z i => (norm_sub_le _ _).trans ((add_le_add
        (hK.particleDrift_le π hn s z i) (h2 (z i))).trans_eq (two_mul M).symm), ?_⟩
      exact fun i => (hK.particleDrift_measurable hS.1.position s i).sub
        (h2m.comp (measurable_pi_apply i))
    · rw [particle_work_eq hn hz]
      filter_upwards [hq.score,ae_restrict_mem measurableSet_Icc] with s hS hst
      intro hpair
      have hf := hq.density s hst
      haveI : IsProbabilityMeasure (laws (iid m N) p s) := hpair.left.probability
      haveI : IsProbabilityMeasure (laws m q s) := hf.probability
      have hkl : densityKL (iid m N) (p s) (joint (fun z i => z i) q s) =
          klDiv (laws (iid m N) p s) (iid (laws m q s) N) := by
        rw [laws, laws, ← hf.tensor_law]
        rfl
      have hfin := hpair.finite
      rw [hkl] at hfin
      rw [entropy, hkl]
      refine (neg_le_abs _).trans ?_
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans (particle_interaction hK hS.1 hS.2 hn hfin).2
  refine ⟨hres.1, ENNReal.div_ne_top hres.1.finite (by exact_mod_cast hn.ne'), ?_⟩
  have hdiv := div_le_div_of_nonneg_right hres.2 (by positivity : (0 : ℝ) ≤ N)
  simp only [particleKL, ENNReal.toReal_div, ENNReal.toReal_natCast]
  rw [add_div, mul_div_assoc, add_div, add_div] at hdiv
  exact hdiv

end Particles
end
end JabinWang.JFA
