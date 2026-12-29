import JabinWang.JFA.PolynomialScore

/-!
# Theorem 2 of Jabin and Wang, JFA 2016

The entropy limit holds on the entire closed time interval. The
marginal bounds in the same statement distinguish exchangeable
solutions from arbitrary labelings. No uniform Fisher information
or propagated moment is an input.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {μ : Measure (Phase V)} [SigmaFinite μ] {k C B : ℝ}
  {d : ℕ} {e : OrthonormalBasis (Fin d) ℝ V}
  {dx dv : Measure V} [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure]
  {q : ℝ → Phase V → ℝ} {K : V → V → V} {X : Point V → V} {S : ℝ → Phase V → V}
  {σ T δ θ M : ℝ}
  {p : ∀ N : ℕ, ℝ → (Fin N → Phase V) → ℝ}
  {U : ∀ N : ℕ, ℝ → (Fin N → Phase V) → Fin N → V} {τ : ℕ → ℝ}

/-- A uniform bound per particle for the initial moment of order 2k. -/
def InitialMoment (μ : Measure (Phase V)) (p : ∀ N : ℕ, ℝ → (Fin N → Phase V) → ℝ)
    (k B : ℝ) :=
  ∀ᶠ N in atTop, Integrable (particleMoment k) (laws (iid μ N) (p N) 0) ∧
    (∫ z, particleMoment k z ∂laws (iid μ N) (p N) 0) ≤ B * N

/-- The two additional assumptions in the vanishing diffusion case. -/
def VanishingData (μ : Measure (Phase V)) (p : ∀ N : ℕ, ℝ → (Fin N → Phase V) → ℝ)
    (S : ℝ → Phase V → V) (T : ℝ) :=
  ∃ k > 0, ∃ C B, PolynomialScore μ S k C T ∧ InitialMoment μ p k B

theorem VanishingData.bounded (hv : VanishingData μ p S T)
    (hK : BoundedForce K M) (e : OrthonormalBasis (Fin d) ℝ V)
    (hm : Measurable (Function.uncurry S)) (hT : 0 ≤ T)
    (h : ∀ᶠ N in atTop, WeakLiouville μ K (p N) (U N) (τ N) T)
    (hn : ∀ᶠ N in atTop, 0 ≤ τ N) (ht : Tendsto τ atTop (𝓝 0)) :
    BoundedReferenceFisher μ p S T := by
  obtain ⟨k,hk,C,B,hpoly,h0⟩ := hv
  refine ⟨3*C^2 * momentFactor d k M 1 T * B * T,?_⟩
  filter_upwards [eventually_gt_atTop 0,h,hn,h0,ht.eventually (gt_mem_nhds zero_lt_one)]
    with N hN hN' hnN hi hu
  exact hpoly.fisher hm hT hN' e hN hK hk.le ⟨hnN,hu.le⟩ hi.1 hi.2

variable (hK : BoundedForce K M) (hz : ∀ a, K a a = 0)
  (hq : StrongVlasov (dx.prod dv) K e q X S σ T)
  (hc : TestContinuity (dx.prod dv) q T) (hi : GradientMass (dx.prod dv) q X S T)
  (hs : ScoreBound (dx.prod dv) q S δ θ T)
  (h : ∀ᶠ N in atTop, WeakLiouville (dx.prod dv) K (p N) (U N) (τ N) T)
  (hp : ∀ᶠ N in atTop, Dissipates (iid (dx.prod dv) N) (p N) (U N) (τ N) T)
  (ht : Tendsto τ atTop (𝓝 σ))
  (h0 : Tendsto (fun N => particleKL (dx.prod dv) (p N 0) (q 0)) atTop (𝓝 0))

include hK hz hq hc hi hs h hp ht h0

/-- Theorem 2 in all diffusion regimes. The extra assumptions at zero
can be dropped if the particle diffusivity eventually vanishes, by
theorem2_equal. -/
theorem theorem2 (hvan : σ = 0 → VanishingData (dx.prod dv) p S T) :
    Chaos (dx.prod dv) p q T := by
  have hn := hp.mono fun _ hN => hN.nonneg
  have hσ := ge_of_tendsto ht hn
  rcases hσ.eq_or_lt with he|hpos
  · have hf := (hvan he.symm).bounded hK e hq.score hq.positive.le h hn (he.symm ▸ ht)
    exact theorem2_diffusion hK hz hq hc hi hs h hp h0 hσ ht (Or.inr (Or.inr ⟨he.symm,hf⟩))
  exact theorem2_positive hK hz hq hc hi hs h hp h0 hpos ht

/-- Uniform normalized entropy convergence needs no symmetry. -/
theorem theorem2_entropy (hvan : σ = 0 → VanishingData (dx.prod dv) p S T) :
    Tendsto (fun N => ⨆ t ∈ Icc 0 T, particleKL (dx.prod dv) (p N t) (q t)) atTop (𝓝 0) :=
  (theorem2 hK hz hq hc hi hs h hp ht h0 hvan).relative

/-- The fixed-label L¹ conclusion for exchangeable laws, uniform in time. -/
theorem theorem2_marginals (hvan : σ = 0 → VanishingData (dx.prod dv) p S T)
    (hex : ∀ᶠ N in atTop, ∀ t ∈ Icc 0 T, ExchangeableDensity (dx.prod dv) (p N t))
    (j : ℕ) (hj : 0 < j) :
    Tendsto (fun N => ⨆ t ∈ Icc 0 T, marginalError (dx.prod dv) j (p N t) (q t))
      atTop (𝓝 0) :=
  (theorem2 hK hz hq hc hi hs h hp ht h0 hvan).fixed hex j hj

end
end JabinWang.JFA
