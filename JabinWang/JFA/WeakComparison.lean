import JabinWang.JFA.LiftedLog
import JabinWang.JFA.LogChaos
import JabinWang.JFA.JointScore

/-!
# Theorems 1 and 2 for compact distributional tests

The approximation here is entirely a property of the one-particle
reference. The comparison solution is tested only with smooth functions
compactly supported in all variables, regardless of the particle count.
-/

namespace JabinWang.JFA

open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {K : V → V → V} {m : Measure (Phase V)} [SigmaFinite m]
  {M B σ T δ θ t τ : ℝ} {q : ℝ → Phase V → ℝ} {S : ℝ → Phase V → V}

theorem reference_of_joint {dx dv : Measure V} [SigmaFinite dx] [SigmaFinite dv]
    (hf : ∀ s ∈ Icc 0 T, Density (dx.prod dv) (q s)) (hd : 0 < δ) (ht : 1 ≤ θ)
    (hw : ∀ᵐ s ∂volume.restrict (Icc 0 T), JointVelocity (dx.prod dv) (q s) (S s) ∧
      ExponentialBound (laws (dx.prod dv) q s) (fun z => ‖S s z‖) δ θ) :
    Reference (dx.prod dv) Prod.fst q S δ θ T := by
  refine ⟨hf,hd,ht,?_⟩
  filter_upwards [hw, ae_restrict_mem measurableSet_Icc] with s hs hst
  haveI : IsProbabilityMeasure (laws (dx.prod dv) q s) := (hf s hst).probability
  exact ⟨hs.1.score_of_growth (hf s hst) hs.2.growth, hs.2⟩

theorem BoundedForce.mean_measurable (hK : BoundedForce K M)
    (hq : Measurable (Function.uncurry q)) :
    Measurable (Function.uncurry (meanDrift m Prod.fst K q)) := by
  let F (w : Point V × Phase V) :=
    (ENNReal.ofReal (q w.1.1 w.2)).toReal • K w.1.2.1 w.2.1
  have hf : Measurable F :=
    ((hq.comp (measurable_fst.fst.prodMk measurable_snd)).ennreal_ofReal.ennreal_toReal).smul
      (hK.measurable.comp (measurable_fst.snd.fst.prodMk measurable_snd.fst))
  have he : Function.uncurry (meanDrift m Prod.fst K q) =
      fun u => ∫ z, F (u,z) ∂m := by
    funext u
    have hm : Measurable (q u.1) := hq.comp (measurable_const.prodMk measurable_id)
    change (∫ z, K u.2.1 z.1 ∂lawOfDensity m (q u.1)) = _
    rw [lawOfDensity,integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  rw [he]
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

/-- Reference hypotheses independent of the weak solution. -/
structure RegularReference (m : Measure (Phase V)) (K : V → V → V)
    (q : ℝ → Phase V → ℝ) (S : ℝ → Phase V → V) (σ T δ θ : ℝ) : Prop where
  reference : Reference m Prod.fst q S δ θ T
  measurable : Measurable (Function.uncurry q)
  bounded : ∃ B, ∀ s ∈ Icc 0 T, ∀ z, q s z ≤ B
  approximate : ∃ (d : ℕ) (e : OrthonormalBasis (Fin d) ℝ V), ∃ B Q G,
    Approximation m e (meanDrift m Prod.fst K q) q S σ T B Q G

/-- A comparison solution with the nonlinear mean-field drift. -/
abbrev WeakVlasov (m : Measure (Phase V)) (K : V → V → V)
    (p : ℝ → Phase V → ℝ) (U : ℝ → Phase V → V) (σ T : ℝ) :=
  KineticLaw (single V) m p (singleScore (meanDrift m Prod.fst K p)) (singleScore U) σ T

/-- A solution of the full N-particle continuity equation with the
off-diagonal Liouville drift. -/
abbrev WeakLiouville (m : Measure (Phase V)) (K : V → V → V) {N : ℕ}
    (p : ℝ → (Fin N → Phase V) → ℝ) (U : ℝ → (Fin N → Phase V) → Fin N → V)
    (τ T : ℝ) :=
  KineticLaw (particles N V) (iid m N) p (particleDrift Prod.fst K N) U τ T

variable (hK : BoundedForce K M) (hq : RegularReference m K q S σ T δ θ)
include hK hq

section Vlasov
variable {p : ℝ → Phase V → ℝ} {U : ℝ → Phase V → V}

theorem RegularReference.vlasovTests (hT : 0 ≤ T) (h : WeakVlasov m K p U σ T)
    (hp : Dissipates m p (singleScore U) σ T) :
    VlasovTests m Prod.fst K p q U S σ T := by
  obtain ⟨d,e,B,Q,G,ha⟩ := hq.approximate
  obtain ⟨C,hb⟩ := hq.bounded
  refine ha.tests (projects_one m) hq.reference.density hb
    (hK.mean_measurable hq.measurable) h hp hT (hp.nonneg.eq_or_lt.imp_left Eq.symm)
    (M := 2 * M) ?_
  intro s hs z i
  have h1 := (hK.meanDrift_bound (q := p) measurable_fst (h.path.density s hs)).1
  have h2 := (hK.meanDrift_bound (q := q) measurable_fst (hq.reference.density s hs)).1
  exact (norm_sub_le _ _).trans ((add_le_add (h1 z) (h2 z)).trans_eq (two_mul M).symm)

/-- Theorem 1 at any entropy trace for a weak Vlasov solution. -/
theorem theorem1_weak (h : WeakVlasov m K p U σ T) (hp : Dissipates m p (singleScore U) σ T)
    (hw : TailControl m m oneSite p T) (h0 : densityKL m (p 0) (q 0) ≠ ∞)
    (ht : t ∈ Icc 0 T) (he : DissipatesAt m p (singleScore U) σ t) :
    LogPair m (p t) (q t) ∧ (densityKL m (p t) (q t)).toReal ≤
      Real.exp (rate M δ θ * t) * (densityKL m (p 0) (q 0)).toReal := by
  obtain ⟨_,hb⟩ := hq.bounded
  exact theorem1_logTests hK hq.reference hb hp hw
    (hq.vlasovTests hK (ht.1.trans ht.2) h hp) h0 ht he

end Vlasov

theorem RegularReference.liouvilleTests {N : ℕ} (hn : 0 < N) (hT : 0 ≤ T)
    {p : ℝ → (Fin N → Phase V) → ℝ} {U : ℝ → (Fin N → Phase V) → Fin N → V}
    (h : WeakLiouville m K p U τ T) (hp : Dissipates (iid m N) p U τ T)
    (hσ : σ = 0 ∨ 0 < τ) : LiouvilleTests m Prod.fst K p q U S τ σ T := by
  obtain ⟨d,e,B,Q,G,ha⟩ := hq.approximate
  obtain ⟨C,hb⟩ := hq.bounded
  refine ha.tests (projects_particles m N) hq.reference.density hb
    (hK.mean_measurable hq.measurable) h hp hT hσ (M := 2 * M) ?_
  intro s hs z i
  have h2 := (hK.meanDrift_bound (q := q) measurable_fst (hq.reference.density s hs)).1
  exact (norm_sub_le _ _).trans ((add_le_add (hK.particleDrift_le Prod.fst hn s z i)
    (h2 (z i))).trans_eq (two_mul M).symm)

/-- Closed-interval propagation of chaos from compact distributional tests. -/
theorem theorem2_weak {p : ∀ N : ℕ, ℝ → (Fin N → Phase V) → ℝ}
    {U : ∀ N : ℕ, ℝ → (Fin N → Phase V) → Fin N → V} {τ : ℕ → ℝ}
    (hz : ∀ a, K a a = 0) (hσ : 0 ≤ σ) (hT : 0 ≤ T)
    (h : ∀ᶠ N in atTop, WeakLiouville m K (p N) (U N) (τ N) T)
    (hp : ∀ᶠ N in atTop, Dissipates (iid m N) (p N) (U N) (τ N) T)
    (he : ∀ᶠ N in atTop, ∀ t ∈ Icc 0 T, DissipatesAt (iid m N) (p N) (U N) (τ N) t)
    (hw : ∀ᶠ N in atTop, TailControl (iid m N) m (fun z i => z i) (p N) T)
    (ht : Tendsto τ atTop (𝓝 σ)) (hd : DiffusionRegime m p U S τ σ T)
    (h0 : Tendsto (fun N => particleKL m (p N 0) (q 0)) atTop (𝓝 0)) :
    Chaos m p q T := by
  obtain ⟨_,hb⟩ := hq.bounded
  refine chaos_logTests hK hz hq.reference hb hp he hw ?_ ht hd h0
  have ha : ∀ᶠ N in atTop, σ = 0 ∨ 0 < τ N := by
    rcases hσ.eq_or_lt with h' | h'
    · exact Eventually.of_forall fun _ => Or.inl h'.symm
    exact (ht.eventually (lt_mem_nhds h')).mono fun _ h'' => Or.inr h''
  filter_upwards [eventually_gt_atTop 0,h,hp,ha] with N hn hN hpN haN
  exact hq.liouvilleTests hK hn hT hN hpN haN

end
end JabinWang.JFA
