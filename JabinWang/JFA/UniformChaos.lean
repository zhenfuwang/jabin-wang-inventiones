import JabinWang.JFA.Marginals
import JabinWang.JFA.ParticleBalance

/-!
# Propagation of chaos uniformly on a closed time interval

The first conclusion is the relative entropy limit of Theorem 2. The
second uses all ordered selections of distinct labels. The last one
gives (1.10) for any fixed labels in an exchangeable family.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

variable {Z : Type*} [MeasurableSpace Z] {m : Measure Z} {T : ℝ}
  {p : ∀ N : ℕ, ℝ → (Fin N → Z) → ℝ} {q : ℝ → Z → ℝ}

/-- A genuine supremum, including both endpoints. -/
def uniformKL (m : Measure Z) {N : ℕ} (p : ℝ → (Fin N → Z) → ℝ)
    (q : ℝ → Z → ℝ) (T : ℝ) :=
  ⨆ t ∈ Icc 0 T, particleKL m (p t) (q t)

def uniformMarginal (m : Measure Z) {N : ℕ} (k : ℕ) (p : ℝ → (Fin N → Z) → ℝ)
    (q : ℝ → Z → ℝ) (T : ℝ) :=
  ⨆ t ∈ Icc 0 T, marginalError m k (p t) (q t)

def uniformRMS (m : Measure Z) {N : ℕ} (k : ℕ) (p : ℝ → (Fin N → Z) → ℝ)
    (q : ℝ → Z → ℝ) (T : ℝ) :=
  ⨆ t ∈ Icc 0 T, rmsMarginalError m k (p t) (q t)

/-- The entropy convergence does not use permutation invariance.
Symmetry is needed for the assertion about specified labels. -/
structure Chaos (m : Measure Z) (p : ∀ N : ℕ, ℝ → (Fin N → Z) → ℝ)
    (q : ℝ → Z → ℝ) (T : ℝ) : Prop where
  relative : Tendsto (fun N => uniformKL m (p N) q T) atTop (𝓝 0)
  averaged : ∀ k : ℕ, 0 < k → Tendsto (fun N => uniformRMS m k (p N) q T) atTop (𝓝 0)
  fixed : (∀ᶠ N in atTop, ∀ t ∈ Icc 0 T, ExchangeableDensity m (p N t)) →
    ∀ k : ℕ, 0 < k → Tendsto (fun N => uniformMarginal m k (p N) q T) atTop (𝓝 0)

theorem marginal_limit {E H : ℕ → ℝ≥0∞} (k : ℕ) (hH : Tendsto H atTop (𝓝 0))
    (hb : ∀ᶠ N in atTop, E N ≤ (2 * k * H N) ^ (1 / 2 : ℝ)) :
    Tendsto E atTop (𝓝 0) := by
  have hm := ENNReal.Tendsto.const_mul (a := 2 * k) hH
    (Or.inr (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top _)))
  have hs := hm.ennrpow_const (1 / 2 : ℝ)
  rw [mul_zero, ENNReal.zero_rpow_of_pos (by norm_num)] at hs
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (Eventually.of_forall fun _ => zero_le _) hb

theorem chaos_of_entropy [SigmaFinite m] (hq : ∀ t ∈ Icc 0 T, Density m (q t))
    (hd : ∀ᶠ N in atTop, ∀ t ∈ Icc 0 T,
      DominatedDensities (iid m N) (p N t) (productDensity N (q t)))
    (h : Tendsto (fun N => uniformKL m (p N) q T) atTop (𝓝 0)) : Chaos m p q T := by
  have hu (N : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) (k : ℕ) :
      (2 * k * particleKL m (p N t) (q t)) ^ (1 / 2 : ℝ) ≤
        (2 * k * uniformKL m (p N) q T) ^ (1 / 2 : ℝ) :=
    ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left
      (le_iSup₂_of_le t ht le_rfl) (by positivity)) (by norm_num)
  refine ⟨h, fun k hk => marginal_limit k h ?_, fun he k hk => marginal_limit k h ?_⟩
  · filter_upwards [hd, eventually_ge_atTop k] with N hN hle
    exact iSup₂_le fun t ht => (rms_bound (hq t ht) (hN t ht) hk hle).trans (hu N t ht k)
  · filter_upwards [hd, he] with N hN heN
    exact iSup₂_le fun t ht =>
      (marginal_bound (hq t ht) (hN t ht) hk (heN t ht)).trans (hu N t ht k)

/-- A finite entropy estimate with any error per particle tending to zero. -/
theorem chaos_of_estimate [SigmaFinite m] {E : ℕ → ℝ} (L : ℝ)
    (hq : ∀ t ∈ Icc 0 T, Density m (q t))
    (h0 : Tendsto (fun N => particleKL m (p N 0) (q 0)) atTop (𝓝 0))
    (hE : Tendsto E atTop (𝓝 0))
    (hb : ∀ᶠ N in atTop, ∀ t ∈ Icc 0 T,
      DominatedDensities (iid m N) (p N t) (productDensity N (q t)) ∧
      particleKL m (p N t) (q t) ≠ ∞ ∧
      (particleKL m (p N t) (q t)).toReal ≤
        L * ((particleKL m (p N 0) (q 0)).toReal + E N + 2 / N)) : Chaos m p q T := by
  refine chaos_of_entropy hq (hb.mono fun _ h t ht => (h t ht).1) ?_
  have ht : Tendsto (fun N => (particleKL m (p N 0) (q 0)).toReal) atTop (𝓝 0) := by
    simpa using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
  have hinv : Tendsto (fun N : ℕ => (2 : ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl := ENNReal.tendsto_ofReal (((ht.add hE).add hinv).const_mul L)
  simp only [add_zero, mul_zero, ENNReal.ofReal_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => zero_le _) ?_
  filter_upwards [hb] with N hN
  refine iSup₂_le fun t ht => ?_
  obtain ⟨_,hf,hb'⟩ := hN t ht
  exact (ENNReal.ofReal_toReal hf).symm.le.trans (ENNReal.ofReal_le_ofReal hb')

section Particles

variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] [CompleteSpace V]
  [SigmaFinite m] {π : Z → X} {K : X → X → V} {M δ θ σ : ℝ} {τ : ℕ → ℝ}
  {S : ℝ → Z → V} {U : ∀ N : ℕ, ℝ → (Fin N → Z) → Fin N → V}

/-- The scalar time traces used below may be specified only for all
sufficiently large N. The limiting initial condition permits infinitely
large KL at a finite number of indices. -/
def ParticleFamily (m : Measure Z) (π : Z → X) (K : X → X → V)
    (p : ∀ N : ℕ, ℝ → (Fin N → Z) → ℝ) (q : ℝ → Z → ℝ)
    (U : ∀ N : ℕ, ℝ → (Fin N → Z) → Fin N → V) (S : ℝ → Z → V)
    (τ : ℕ → ℝ) (σ T : ℝ) : Prop :=
  ∀ᶠ N in atTop, ParticleBalance m π K (p N) q (U N) S (τ N) σ T ∧
    ∀ t ∈ Icc 0 T, ParticleTrace m π K (p N) q (U N) S (τ N) σ t

/-- Per-particle control of the diffusion error. -/
def SmallDiffusionLoss (m : Measure Z) (p : ∀ N : ℕ, ℝ → (Fin N → Z) → ℝ)
    (U : ∀ N : ℕ, ℝ → (Fin N → Z) → Fin N → V) (S : ℝ → Z → V)
    (τ : ℕ → ℝ) (σ T : ℝ) : Prop :=
  ∃ D : ℕ → ℝ, Tendsto (fun N => D N / (N : ℝ)) atTop (𝓝 0) ∧
    ∀ᶠ N in atTop, DiffusionControl (laws (iid m N) (p N)) (U N) (tensorScore N S)
      (τ N) σ T (D N)

/-- Theorem 2 from the raw entropy and test balances. -/
theorem theorem2_balance (hK : BoundedForce K M) (hq : Reference m π q S δ θ T)
    (hb : ParticleFamily m π K p q U S τ σ T)
    (hd : SmallDiffusionLoss m p U S τ σ T)
    (h0 : Tendsto (fun N => particleKL m (p N 0) (q 0)) atTop (𝓝 0)) :
    Chaos m p q T := by
  obtain ⟨D,hD,hc⟩ := hd
  have hr := rate_nonneg hK.nonneg hq.positive hq.one_le
  refine chaos_of_estimate (Real.exp (rate M δ θ * T)) hq.density h0 hD ?_
  filter_upwards [eventually_gt_atTop 0, hb, hc] with N hn hN hcN
  intro t ht
  have he := hN.2 t ht
  obtain ⟨hf,h⟩ := theorem2_finite hn hK hq hN.1 hcN ht he
  refine ⟨he.logs.dominated,hf,?_⟩
  have hp := add_nonneg (ENNReal.toReal_nonneg (a := particleKL m (p N t) (q t)))
    (show (0 : ℝ) ≤ 2 / N by positivity)
  have ha := nonneg_of_mul_nonneg_right (hp.trans h) (Real.exp_pos _)
  exact (le_add_of_nonneg_right (by positivity)).trans (h.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hr)) ha))

end Particles
end
end JabinWang.JFA
