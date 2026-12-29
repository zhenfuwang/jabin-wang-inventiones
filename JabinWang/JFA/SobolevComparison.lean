import JabinWang.JFA.ProductTraces

/-!
# Weak-strong comparison and propagation of chaos at every time

The strong solution is specified by its spatial weak derivatives, the
interior kinetic equation, weak traces and (1.8). The weak solution is
specified by compact tests. The Boltzmann inequality need hold only at
almost every time.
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
  (hK : BoundedForce K M) (hq : StrongVlasov (dx.prod dv) K e q X S σ T)
  (hc : TestContinuity (dx.prod dv) q T) (hs : ScoreBound (dx.prod dv) q S δ θ T)

include hK hq hc hs

section Vlasov
variable {p : ℝ → Phase V → ℝ} {U : ℝ → Phase V → V}
  (h : WeakVlasov (dx.prod dv) K p U σ T) (hp : Dissipates (dx.prod dv) p (singleScore U) σ T)
  (hw : TailControl (dx.prod dv) (dx.prod dv) oneSite p T)
include h hp hw

theorem theorem1_sobolev_trace (h0 : densityKL (dx.prod dv) (p 0) (q 0) ≠ ∞)
    {s : ℝ} (hst : s ∈ Icc 0 T) (hd : DissipatesAt (dx.prod dv) p (singleScore U) σ s) :
    densityKL (dx.prod dv) (p s) (q s) ≠ ∞ ∧
      (densityKL (dx.prod dv) (p s) (q s)).toReal ≤
        Real.exp (rate M δ θ * s) * (densityKL (dx.prod dv) (p 0) (q 0)).toReal := by
  obtain ⟨r,hr,_,he⟩ := hq.regularVersion hK hc hs
  have he0 := densityKL_congr (ae_eq_refl (p 0)) (he 0 (left_mem_Icc.mpr hq.positive.le))
  have hi : densityKL (dx.prod dv) (p 0) (r 0) ≠ ∞ := he0.trans_ne h0
  have hu := theorem1_weak hK hr h hp hw hi hst hd
  have het := densityKL_congr (ae_eq_refl (p s)) (he s hst)
  exact ⟨het.symm.trans_ne hu.1.finite,
    (congrArg ENNReal.toReal het.symm).le.trans (hu.2.trans_eq
      (congrArg (fun a : ℝ≥0∞ => Real.exp (rate M δ θ * s) * a.toReal) he0))⟩

/-- Theorem 1 at every time for the weakly continuous representatives. -/
theorem theorem1_sobolev (h0 : densityKL (dx.prod dv) (p 0) (q 0) ≠ ∞) (ht : t ∈ Icc 0 T) :
    densityKL (dx.prod dv) (p t) (q t) ≠ ∞ ∧ (densityKL (dx.prod dv) (p t) (q t)).toReal ≤
      Real.exp (rate M δ θ * t) * (densityKL (dx.prod dv) (p 0) (q 0)).toReal := by
  have hT := hq.positive
  let A := fun s => Real.exp (rate M δ θ * s) * (densityKL (dx.prod dv) (p 0) (q 0)).toReal
  have ha : ContinuousOn A (Icc 0 T) :=
    (continuousOn_const.mul continuousOn_id).rexp.mul continuousOn_const
  have hwk : TestContinuity (dx.prod dv) p T := h.transport.testContinuity h.path hT.le
  change densityKL (dx.prod dv) (p t) (q t) ≠ ∞ ∧ (densityKL (dx.prod dv) (p t) (q t)).toReal ≤ A t
  exact kl_closed (m := (dx.prod dv)) (P := p) (Q := q) (A := A) (ν := (dx.prod dv))
    Measure.AbsolutelyContinuous.rfl hT h.path hq.path hwk hc ha
    ((hp.traces.and (ae_restrict_mem measurableSet_Icc)).mono fun _ hv =>
      theorem1_sobolev_trace hK hq hc hs h hp hw h0 hv.2 hv.1) ht

theorem uniqueness_sobolev (h0 : p 0 =ᵐ[(dx.prod dv)] q 0) (ht : t ∈ Icc 0 T) : p t =ᵐ[(dx.prod dv)] q t := by
  have he (s) (hS : s ∈ Icc 0 T) : densityKL (dx.prod dv) (p s) (q s) = 0 ↔ p s =ᵐ[(dx.prod dv)] q s :=
    densityKL_eq_zero_iff (h.path.density _ hS).ae_nonneg (hq.path.density _ hS).ae_nonneg
      (h.path.density _ hS).mass (hq.path.density _ hS).mass
  have hz := (he 0 (left_mem_Icc.mpr hq.positive.le)).mpr h0
  obtain ⟨hf,hb⟩ := theorem1_sobolev hK hq hc hs h hp hw (hz.trans_ne ENNReal.zero_ne_top) ht
  rw [hz,ENNReal.toReal_zero,mul_zero] at hb
  exact (he t ht).mp ((ENNReal.toReal_eq_zero_iff _).mp
    (le_antisymm hb ENNReal.toReal_nonneg) |>.resolve_right hf)

end Vlasov

section Particles

variable {N : ℕ} {p : ℝ → (Fin N → Phase V) → ℝ}
  {U : ℝ → (Fin N → Phase V) → Fin N → V} {τ : ℝ}

/-- The finite-N comparison, before taking the supremum or dropping the
additive term on the left. -/
theorem theorem2_sobolev_finite (hn : 0 < N) (hz : ∀ a, K a a = 0)
    (h : WeakLiouville (dx.prod dv) K p U τ T) (hp : Dissipates (iid (dx.prod dv) N) p U τ T)
    (hw : TailControl (iid (dx.prod dv) N) (dx.prod dv) (fun z i => z i) p T)
    (hσ : σ = 0 ∨ 0 < τ)
    (hd : LossBound (laws (iid (dx.prod dv) N) p) U (tensorScore N S) τ σ T D)
    (h0 : particleKL (dx.prod dv) (p 0) (q 0) ≠ ∞) (ht : t ∈ Icc 0 T) :
    particleKL (dx.prod dv) (p t) (q t) ≠ ∞ ∧
      (particleKL (dx.prod dv) (p t) (q t)).toReal + 2 / N ≤ Real.exp (rate M δ θ * t) *
        ((particleKL (dx.prod dv) (p 0) (q 0)).toReal + D / N + 2 / N) := by
  obtain ⟨r,hr,hcr,he⟩ := hq.regularVersion hK hc hs
  have hT := hq.positive
  have he0 := particle_congr (p 0) (he 0 (left_mem_Icc.mpr hT.le))
  have het := particle_congr (p t) (he t ht)
  rw [← he0,← het,← le_sub_iff_add_le]
  let A := fun s => Real.exp (rate M δ θ * s) *
    ((particleKL (dx.prod dv) (p 0) (r 0)).toReal + D / N + 2 / N) - 2 / N
  have ha : ContinuousOn A (Icc 0 T) :=
    ((continuousOn_const.mul continuousOn_id).rexp.mul continuousOn_const).sub continuousOn_const
  have hpath : DensityPath (dx.prod dv) r T := ⟨hr.measurable,hr.reference.density⟩
  obtain ⟨B,hb⟩ := hr.bounded
  have htensor := hpath.tensorContinuity N (fun z =>
    (hcr.comp (continuous_id.prodMk (continuous_const (y := z)))).continuousOn) hb
  refine particle_closed hn hT h.path hpath (h.transport.testContinuity h.path hT.le)
    htensor ha ?_ ht
  have htest := hr.liouvilleTests hK hn hT.le h hp hσ
  filter_upwards [hp.traces,ae_restrict_mem measurableSet_Icc] with s hds hst
  obtain ⟨_,hf,hl⟩ := theorem2_logTests hn hK hz hr.reference hb hp hw htest hd
    (he0.trans_ne h0) hst hds
  exact ⟨hf,le_sub_iff_add_le.mpr hl⟩

end Particles

theorem theorem2_sobolev {p : ∀ N : ℕ, ℝ → (Fin N → Phase V) → ℝ}
    {U : ∀ N : ℕ, ℝ → (Fin N → Phase V) → Fin N → V} {τ : ℕ → ℝ}
    (hz : ∀ a, K a a = 0) (hσ : 0 ≤ σ)
    (h : ∀ᶠ N in atTop, WeakLiouville (dx.prod dv) K (p N) (U N) (τ N) T)
    (hp : ∀ᶠ N in atTop, Dissipates (iid (dx.prod dv) N) (p N) (U N) (τ N) T)
    (hw : ∀ᶠ N in atTop, TailControl (iid (dx.prod dv) N) (dx.prod dv) (fun z i => z i) (p N) T)
    (ht : Tendsto τ atTop (𝓝 σ)) (hd : DiffusionRegime (dx.prod dv) p U S τ σ T)
    (h0 : Tendsto (fun N => particleKL (dx.prod dv) (p N 0) (q 0)) atTop (𝓝 0)) :
    Chaos (dx.prod dv) p q T := by
  obtain ⟨D,hD,hcD⟩ := hd.loss hp ht
  have hr := rate_nonneg hK.nonneg hs.1 hs.2.1
  have ha : ∀ᶠ N in atTop, σ = 0 ∨ 0 < τ N := by
    rcases hσ.eq_or_lt with h' | h'
    · exact Eventually.of_forall fun _ => Or.inl h'.symm
    exact (ht.eventually (lt_mem_nhds h')).mono fun _ h'' => Or.inr h''
  refine chaos_of_estimate (Real.exp (rate M δ θ * T)) hq.path.density h0 hD ?_
  filter_upwards [eventually_gt_atTop 0,h,hp,hw,ha,hcD,
    h0.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with N hn hN hpN hwN haN hdN hfin
  intro s hst
  obtain ⟨hf,hl⟩ := theorem2_sobolev_finite hK hq hc hs hn hz hN hpN hwN haN hdN hfin.ne hst
  refine ⟨dominated_of_finite (hN.path.density s hst) ((hq.path.density s hst).tensor N)
    (finite_of_particleKL hf),hf,?_⟩
  refine (le_add_of_nonneg_right (by positivity)).trans (hl.trans ?_)
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hst.2 hr))
    (add_nonneg (add_nonneg ENNReal.toReal_nonneg (div_nonneg hdN.nonneg
      (Nat.cast_nonneg _))) (by positivity))

end
end JabinWang.JFA
