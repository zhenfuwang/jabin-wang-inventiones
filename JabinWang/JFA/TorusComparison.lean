import JabinWang.JFA.TorusTail

/-!
# Weak–strong comparison on a flat position torus

The weak equation uses tests glued across opposite faces. No tail,
uniform dissipation or regularization hypothesis is imposed in the
finite particle estimate. The estimate holds at every trace.
-/

namespace JabinWang.JFA.TorusCell
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {C : TorusCell V} {dx dv : Measure V} [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure]
  {d : ℕ} {e : OrthonormalBasis (Fin d) ℝ V}
  {q : ℝ → Phase V → ℝ} {K : V → V → V} {X : Point V → V} {S : ℝ → Phase V → V}
  {σ T δ θ M : ℝ}

private theorem product_haar {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    (m : Measure Y) [m.IsAddHaarMeasure] (N : ℕ) : (iid m N).IsAddHaarMeasure := by
  infer_instance

variable (hK : BoundedForce K M) (hq : C.Strong dx dv K e q X S σ T δ θ)
  {t : ℝ}
include hK hq

section Single
variable {p : ℝ → Phase V → ℝ} {U : ℝ → Phase V → V}
  (h : C.VlasovData dx dv K e p U σ T)
include h

theorem theorem1 (h0 : densityKL (C.phase dx dv) (p 0) (q 0) ≠ ∞) (ht : t ∈ Icc 0 T) :
    densityKL (C.phase dx dv) (p t) (q t) ≠ ∞ ∧
      (densityKL (C.phase dx dv) (p t) (q t)).toReal ≤
        Real.exp (rate M δ θ * t) * (densityKL (C.phase dx dv) (p 0) (q 0)).toReal := by
  obtain ⟨r,hr,hcr,he⟩ := hq.representative
  have hT := hq.positive
  have he0 := densityKL_congr (ae_eq_refl (p 0)) (he 0 (left_mem_Icc.mpr hT.le))
  have het := densityKL_congr (ae_eq_refl (p t)) (he t ht)
  rw [← he0,← het]
  let A := fun s => Real.exp (rate M δ θ * s) * (densityKL (C.phase dx dv) (p 0) (r 0)).toReal
  have ha : ContinuousOn A (Icc 0 T) :=
    (continuousOn_const.mul continuousOn_id).rexp.mul continuousOn_const
  obtain ⟨B,hb⟩ := hr.upper hcr.continuousOn
  have hw := (h.weak hK hT.le).transport.cellContinuity h.path hT.le (C.inside dx dv)
  have hc := hr.path.testContinuity (fun z =>
    (hcr.comp (continuous_id.prodMk (continuous_const (y := z)))).continuousOn) hb
  refine kl_closed (C.phase_ac dx dv) hT h.path hr.path hw hc ha ?_ ht
  have hu := hq.single_tail hK h h0
  have hv := hr.vlasovTests hK h hcr.continuousOn
  filter_upwards [h.entropy.traces,ae_restrict_mem measurableSet_Icc] with s hd hs
  obtain ⟨hf,hl⟩ := theorem1_logTests hK (hr.reference hr.exponential) hb h.entropy hu hv
    (he0.trans_ne h0) hs hd
  exact ⟨hf.finite,hl⟩

theorem uniqueness (h0 : p 0 =ᵐ[C.phase dx dv] q 0) (ht : t ∈ Icc 0 T) :
    p t =ᵐ[C.phase dx dv] q t := by
  have he (s) (hS : s ∈ Icc 0 T) :
      densityKL (C.phase dx dv) (p s) (q s) = 0 ↔ p s =ᵐ[C.phase dx dv] q s :=
    densityKL_eq_zero_iff (h.path.density _ hS).ae_nonneg (hq.path.density _ hS).ae_nonneg
      (h.path.density _ hS).mass (hq.path.density _ hS).mass
  have hz := (he 0 (left_mem_Icc.mpr hq.positive.le)).mpr h0
  obtain ⟨hf,hb⟩ := theorem1 hK hq h (hz.trans_ne ENNReal.zero_ne_top) ht
  rw [hz,ENNReal.toReal_zero,mul_zero] at hb
  exact (he t ht).mp ((ENNReal.toReal_eq_zero_iff _).mp
    (le_antisymm hb ENNReal.toReal_nonneg) |>.resolve_right hf)

end Single

theorem theorem2_finite {N : ℕ} {p : ℝ → (Fin N → Phase V) → ℝ}
    {U : ℝ → (Fin N → Phase V) → Fin N → V} {τ D : ℝ} (hn : 0 < N) (hz : ∀ a, K a a = 0)
    (h : C.LiouvilleData dx dv K e p U τ T) (hσ : σ = 0 ∨ 0 < τ)
    (hd : LossBound (laws (iid (C.phase dx dv) N) p) U (tensorScore N S) τ σ T D)
    (h0 : particleKL (C.phase dx dv) (p 0) (q 0) ≠ ∞) (ht : t ∈ Icc 0 T) :
    particleKL (C.phase dx dv) (p t) (q t) ≠ ∞ ∧
      (particleKL (C.phase dx dv) (p t) (q t)).toReal + 2 / N ≤ Real.exp (rate M δ θ * t) *
        ((particleKL (C.phase dx dv) (p 0) (q 0)).toReal + D / N + 2 / N) := by
  obtain ⟨r,hr,hcr,he⟩ := hq.representative
  have hT := hq.positive
  have he0 := particle_congr (p 0) (he 0 (left_mem_Icc.mpr hT.le))
  have het := particle_congr (p t) (he t ht)
  rw [← he0,← het,← le_sub_iff_add_le]
  let A := fun s => Real.exp (rate M δ θ * s) *
    ((particleKL (C.phase dx dv) (p 0) (r 0)).toReal + D / N + 2 / N) - 2 / N
  have ha : ContinuousOn A (Icc 0 T) :=
    ((continuousOn_const.mul continuousOn_id).rexp.mul continuousOn_const).sub continuousOn_const
  obtain ⟨B,hb⟩ := hr.upper hcr.continuousOn
  have htensor := hr.path.tensorContinuity N (fun z =>
    (hcr.comp (continuous_id.prodMk (continuous_const (y := z)))).continuousOn) hb
  have hw := (h.weak hK hT.le hn).transport.cellContinuity h.path hT.le (C.joint_inside dx dv N)
  haveI : (dx.prod dv).IsAddHaarMeasure := by infer_instance
  haveI : (iid (dx.prod dv) N).IsAddHaarMeasure := product_haar _ _
  refine particle_closed_ac (C.joint_ac dx dv N) hn hT h.path hr.path hw htensor ha ?_ ht
  have htest := hr.liouvilleTests hK h hcr.continuousOn hn hσ
  have hu := hq.particle_tail hK hn h h0
  filter_upwards [h.entropy.traces,ae_restrict_mem measurableSet_Icc] with s hds hst
  obtain ⟨_,hf,hl⟩ := theorem2_logTests hn hK hz (hr.reference hr.exponential) hb h.entropy
    hu htest hd (he0.trans_ne h0) hst hds
  exact ⟨hf,le_sub_iff_add_le.mpr hl⟩

variable {p : ∀ N : ℕ, ℝ → (Fin N → Phase V) → ℝ}
  {U : ∀ N : ℕ, ℝ → (Fin N → Phase V) → Fin N → V} {τ : ℕ → ℝ}
  (hz : ∀ a, K a a = 0)
  (h : ∀ᶠ N in atTop, C.LiouvilleData dx dv K e (p N) (U N) (τ N) T)
  (ht : Tendsto τ atTop (𝓝 σ))
  (h0 : Tendsto (fun N => particleKL (C.phase dx dv) (p N 0) (q 0)) atTop (𝓝 0))
include hz h ht h0

theorem theorem2_regime (hd : DiffusionRegime (C.phase dx dv) p U S τ σ T) :
    Chaos (C.phase dx dv) p q T := by
  obtain ⟨D,hD,hcD⟩ := hd.loss (h.mono fun _ hN => hN.entropy) ht
  have hr := rate_nonneg hK.nonneg hq.exponential.1 hq.exponential.2.1
  have ha : ∀ᶠ N in atTop, σ = 0 ∨ 0 < τ N := by
    rcases hq.diffusion.eq_or_lt with h' | h'
    · exact Eventually.of_forall fun _ => Or.inl h'.symm
    exact (ht.eventually (lt_mem_nhds h')).mono fun _ h'' => Or.inr h''
  refine chaos_of_estimate (Real.exp (rate M δ θ * T)) hq.path.density h0 hD ?_
  filter_upwards [eventually_gt_atTop 0,h,ha,hcD,
    h0.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with N hn hN haN hdN hfin
  intro s hst
  obtain ⟨hf,hl⟩ := theorem2_finite hK hq hn hz hN haN hdN hfin.ne hst
  refine ⟨dominated_of_finite (hN.path.density s hst) ((hq.path.density s hst).tensor N)
    (finite_of_particleKL hf),hf,?_⟩
  refine (le_add_of_nonneg_right (by positivity)).trans (hl.trans ?_)
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hst.2 hr))
    (add_nonneg (add_nonneg ENNReal.toReal_nonneg (div_nonneg hdN.nonneg
      (Nat.cast_nonneg _))) (by positivity))

theorem theorem2_positive (hσ : 0 < σ) : Chaos (C.phase dx dv) p q T :=
  theorem2_regime hK hq hz h ht h0
    (Or.inr (Or.inl ⟨hσ,hq.boundedDissipation hK h ht h0⟩))

omit ht in
theorem theorem2_equal (he : ∀ᶠ N in atTop, τ N = σ) : Chaos (C.phase dx dv) p q T :=
  theorem2_regime hK hq hz h (tendsto_const_nhds.congr' (he.mono fun _ he' => he'.symm))
    h0 (Or.inl he)

end
end JabinWang.JFA.TorusCell
