import JabinWang.JFA.TraceLimit

/-!
# Continuous Sobolev representatives and invariance under changes on null sets

We keep the weak derivatives and the velocity score. The density is
changed on a null set of each spatial slice, including at time zero.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ContDiff Topology RealInnerProductSpace ENNReal
noncomputable section

variable {Y : Type*} [MeasurableSpace Y] {m : Measure Y} {T : ℝ}
  {p r : ℝ → Y → ℝ}

theorem laws_eq {s : ℝ} (he : p s =ᵐ[m] r s) : laws m p s = laws m r s :=
  withDensity_congr_ae (he.fun_comp ENNReal.ofReal)

theorem DensityPath.replace (h : DensityPath m p T) (hm : Measurable (Function.uncurry r))
    (hn : ∀ t ∈ Icc 0 T, ∀ z, 0 ≤ r t z) (he : ∀ t ∈ Icc 0 T, r t =ᵐ[m] p t) :
    DensityPath m r T :=
  ⟨hm,fun t ht => ⟨hm.of_uncurry_left,hn t ht,
    (integral_congr_ae (he t ht)).trans (h.density t ht).mass⟩⟩

theorem cylinder_congr [SigmaFinite m] (hp : Measurable (Function.uncurry p))
    (hr : Measurable (Function.uncurry r))
    (he : ∀ᵐ s ∂volume.restrict (Icc 0 T), p s =ᵐ[m] r s) :
    Function.uncurry p =ᵐ[cylinder m T] Function.uncurry r :=
  (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hp hr)).mpr he

theorem partial_congr [NormedAddCommGroup Y] [NormedSpace ℝ Y] {a b f g : Y → ℝ} {v : Y}
    (h : WeakPartial m a f v) (ha : a =ᵐ[m] b) (hf : f =ᵐ[m] g) : WeakPartial m b g v := by
  intro ψ hψ hc
  exact (integral_congr_ae (ha.symm.mono fun _ he => congrArg (· * _) he)).trans
    ((h ψ hψ hc).trans (congrArg Neg.neg
      (integral_congr_ae (hf.mono fun _ he => congrArg (· * _) he))))

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {d : ℕ} {e : OrthonormalBasis (Fin d) ℝ V} {μ : Measure (Phase V)}
  {q q' : ℝ → Phase V → ℝ} {K : V → V → V} {X : Point V → V} {S : ℝ → Phase V → V}
  {σ δ θ M : ℝ}

omit [BorelSpace V] [FiniteDimensional ℝ V] in
theorem KineticEquation.congr {ν : Measure (Point V)} {f f' A A' : Point V → ℝ}
    {G G' : Point V → V} (h : KineticEquation ν e f A G σ T)
    (hf : f =ᵐ[ν] f') (ha : A =ᵐ[ν] A') (hg : G =ᵐ[ν] G') :
    KineticEquation ν e f' A' G' σ T := by
  intro ψ hd hs ht
  refine Eq.trans ?_ ((h ψ hd hs ht).trans ?_)
  · exact integral_congr_ae (hf.symm.mono fun _ he => congrArg (· * _) he)
  · refine congrArg₂ (· + ·) (integral_congr_ae (ha.mono fun _ he => congrArg (· * _) he))
      (congrArg (σ * ·) (Finset.sum_congr rfl fun i _ => ?_))
    exact integral_congr_ae (hg.mono fun _ he => congrArg (fun v => ⟪e i,v⟫ * _) he)

omit [BorelSpace V] [FiniteDimensional ℝ V] in
theorem StrongVlasov.replace [SigmaFinite μ] (h : StrongVlasov μ K e q X S σ T)
    (hp : DensityPath μ q' T) (he : ∀ᵐ s ∂volume.restrict (Icc 0 T), q s =ᵐ[μ] q' s) :
    StrongVlasov μ K e q' X S σ T := by
  have hu := cylinder_congr h.path.measurable hp.measurable he
  have hg : velocityGradient q S =ᵐ[cylinder μ T] velocityGradient q' S :=
    hu.mono fun _ hh => congrArg (· • _) hh
  refine ⟨h.positive,hp,h.space,h.score,?_,?_,?_,h.equation.congr hu ?_ hg⟩
  · obtain ⟨B,hB,hb⟩ := h.bounded
    refine ⟨B,hB,?_⟩
    filter_upwards [hb,hu,hg] with w hw hq hG
    change q w.1 w.2 = q' w.1 w.2 at hq
    rwa [← hq,← hG]
  · filter_upwards [he,h.dx] with s hs hx
    exact fun v => partial_congr (hx v) hs (ae_eq_refl _)
  · filter_upwards [he,h.dv] with s hs hv
    exact fun v => partial_congr (hv v) hs (hs.mono fun _ hh => congrArg (· * _) hh)
  · have he' : ∀ᵐ u ∂cylinder μ T, laws μ q u.1 = laws μ q' u.1 :=
      Measure.quasiMeasurePreserving_fst.ae (he.mono fun _ hs => laws_eq hs)
    filter_upwards [he',hg] with w hw hG
    rw [transportTerm,transportTerm,meanDrift,meanDrift,hw,hG]

omit [BorelSpace V] [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] in
theorem ScoreBound.replace (h : ScoreBound μ q S δ θ T)
    (he : ∀ᵐ s ∂volume.restrict (Icc 0 T), q s =ᵐ[μ] q' s) :
    ScoreBound μ q' S δ θ T := by
  refine ⟨h.1,h.2.1,?_⟩
  filter_upwards [he,h.2.2] with s hs ht
  rwa [← laws_eq hs]

theorem StrongVlasov.representative [μ.IsAddHaarMeasure] (h : StrongVlasov μ K e q X S σ T)
    (ht : TestContinuity μ q T) :
    ∃ r, StrongVlasov μ K e r X S σ T ∧ Continuous (Function.uncurry r) ∧
      ∀ t ∈ Icc 0 T, r t =ᵐ[μ] q t := by
  obtain ⟨v,hv,_,he⟩ := h.traceLimit ht
  let clamp (t : ℝ) := max 0 (min t T)
  have hc : Continuous clamp := continuous_const.sup (continuous_id.inf continuous_const)
  have hb : ∀ t, clamp t ∈ Icc 0 T := fun _ =>
    ⟨le_max_left _ _,max_le h.positive.le (min_le_right _ _)⟩
  let r (s : ℝ) (z : Phase V) := max (v (clamp s) z) 0
  have hr : Continuous (Function.uncurry r) :=
    (ContinuousOn.comp_continuous hv ((hc.comp continuous_fst).prodMk continuous_snd)
      (fun w => ⟨hb w.1,mem_univ _⟩)).sup continuous_const
  have hq (t) (hs : t ∈ Icc 0 T) : r t =ᵐ[μ] q t := by
    filter_upwards [he t hs] with z hz
    simp only [r,clamp,min_eq_left hs.2,max_eq_right hs.1,hz,
      max_eq_left ((h.path.density _ hs).nonneg z)]
  exact ⟨r,h.replace (h.path.replace hr.measurable (fun _ _ _ => le_max_right _ _) hq)
    ((ae_restrict_mem measurableSet_Icc).mono fun s hs => (hq s hs).symm),hr,hq⟩

theorem StrongVlasov.regularVersion {dx dv : Measure V}
    [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure] (hK : BoundedForce K M)
    (h : StrongVlasov (dx.prod dv) K e q X S σ T) (ht : TestContinuity (dx.prod dv) q T)
    (hs : ScoreBound (dx.prod dv) q S δ θ T) :
    ∃ r, RegularReference (dx.prod dv) K r S σ T δ θ ∧
      Continuous (Function.uncurry r) ∧ ∀ t ∈ Icc 0 T, r t =ᵐ[dx.prod dv] q t := by
  obtain ⟨r,hr,hc,he⟩ := h.representative ht
  exact ⟨r,hr.regular hK hc.continuousOn (hs.replace
    ((ae_restrict_mem measurableSet_Icc).mono fun s ht => (he s ht).symm)),hc,he⟩

end
end JabinWang.JFA
