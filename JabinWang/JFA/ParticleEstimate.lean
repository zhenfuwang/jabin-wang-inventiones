import JabinWang.JFA.Theorem1

/-!
# Particle estimates without auxiliary assumptions on tails

At positive limiting diffusivity, the mismatch cost is controlled by
the dissipated entropy. For equal diffusivities, including zero, it
vanishes at every particle number.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {d : ℕ} {e : OrthonormalBasis (Fin d) ℝ V}
  {dx dv : Measure V} [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure]
  {q : ℝ → Phase V → ℝ} {K : V → V → V} {X : Point V → V} {S : ℝ → Phase V → V}
  {σ T δ θ M t D : ℝ}
  (hK : BoundedForce K M) (hz : ∀ a, K a a = 0)
  (hq : StrongVlasov (dx.prod dv) K e q X S σ T)
  (hc : TestContinuity (dx.prod dv) q T) (hi : GradientMass (dx.prod dv) q X S T)
  (hs : ScoreBound (dx.prod dv) q S δ θ T)

include hK hz hq hc hi hs

section Finite
variable {N : ℕ} {p : ℝ → (Fin N → Phase V) → ℝ}
  {U : ℝ → (Fin N → Phase V) → Fin N → V} {τ : ℝ}

/-- Quantitative comparison at finite particle number. -/
theorem theorem2_finite_cost (hn : 0 < N)
    (h : WeakLiouville (dx.prod dv) K p U τ T) (hp : Dissipates (iid (dx.prod dv) N) p U τ T)
    (hσ : σ = 0 ∨ 0 < τ)
    (hd : LossBound (laws (iid (dx.prod dv) N) p) U (tensorScore N S) τ σ T D)
    (h0 : particleKL (dx.prod dv) (p 0) (q 0) ≠ ∞) (ht : t ∈ Icc 0 T) :
    particleKL (dx.prod dv) (p t) (q t) ≠ ∞ ∧
      (particleKL (dx.prod dv) (p t) (q t)).toReal + 2 / N ≤ Real.exp (rate M δ θ * t) *
        ((particleKL (dx.prod dv) (p 0) (q 0)).toReal + D / N + 2 / N) := by
  have hw := (hq.weight hc hi).particle_tail hK
    (hq.path.density 0 (left_mem_Icc.mpr hq.positive.le)) hn h hp h0
  exact theorem2_sobolev_finite hK hq hc hs hn hz h hp hw hσ hd h0 ht

/-- No additional moment is needed even in the purely deterministic case. -/
theorem theorem2_finite_equal (hn : 0 < N)
    (h : WeakLiouville (dx.prod dv) K p U σ T) (hp : Dissipates (iid (dx.prod dv) N) p U σ T)
    (h0 : particleKL (dx.prod dv) (p 0) (q 0) ≠ ∞) (ht : t ∈ Icc 0 T) :
    particleKL (dx.prod dv) (p t) (q t) ≠ ∞ ∧
      (particleKL (dx.prod dv) (p t) (q t)).toReal + 2 / N ≤ Real.exp (rate M δ θ * t) *
        ((particleKL (dx.prod dv) (p 0) (q 0)).toReal + 2 / N) := by
  have ha : σ = 0 ∨ 0 < σ := hp.nonneg.eq_or_lt.imp_left Eq.symm
  simpa only [zero_div,add_zero] using theorem2_finite_cost hK hz hq hc hi hs hn h hp ha
    (LossBound.equal hp.nonneg _ _ _ _) h0 ht

end Finite

variable {p : ∀ N : ℕ, ℝ → (Fin N → Phase V) → ℝ}
  {U : ∀ N : ℕ, ℝ → (Fin N → Phase V) → Fin N → V} {τ : ℕ → ℝ}
  (h : ∀ᶠ N in atTop, WeakLiouville (dx.prod dv) K (p N) (U N) (τ N) T)
  (hp : ∀ᶠ N in atTop, Dissipates (iid (dx.prod dv) N) (p N) (U N) (τ N) T)
  (h0 : Tendsto (fun N => particleKL (dx.prod dv) (p N 0) (q 0)) atTop (𝓝 0))

include h hp h0

theorem theorem2_diffusion (hσ : 0 ≤ σ) (ht : Tendsto τ atTop (𝓝 σ))
    (hd : DiffusionRegime (dx.prod dv) p U S τ σ T) : Chaos (dx.prod dv) p q T := by
  have hw := (hq.weight hc hi).tails hK
    (hq.path.density 0 (left_mem_Icc.mpr hq.positive.le)) h hp h0
  exact theorem2_sobolev hK hq hc hs hz hσ h hp hw ht hd h0

theorem theorem2_equal (he : ∀ᶠ N in atTop, τ N = σ) : Chaos (dx.prod dv) p q T := by
  have ht : Tendsto τ atTop (𝓝 σ) := tendsto_const_nhds.congr' (he.mono fun _ hh => hh.symm)
  have hσ := ge_of_tendsto ht (hp.mono fun _ hp' => hp'.nonneg)
  exact theorem2_diffusion hK hz hq hc hi hs h hp h0 hσ ht (Or.inl he)

theorem theorem2_positive (hσ : 0 < σ) (ht : Tendsto τ atTop (𝓝 σ)) :
    Chaos (dx.prod dv) p q T := by
  have hd := (hq.weight hc hi).boundedDissipation hK
    (hq.path.density 0 (left_mem_Icc.mpr hq.positive.le)) h hp h0 hq.positive ht
  exact theorem2_diffusion hK hz hq hc hi hs h hp h0 hσ.le ht (Or.inr (Or.inl ⟨hσ,hd⟩))

end
end JabinWang.JFA
