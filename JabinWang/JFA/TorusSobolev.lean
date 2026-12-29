import JabinWang.JFA.TorusTiling
import JabinWang.JFA.ReferenceEquation

/-!
# Periodic Sobolev solutions on the covering space

Integral bounds use one fundamental cell. Distributional derivatives
in position are taken on the whole covering space, which includes the
matching condition at cell faces. Velocity derivatives also restrict to
the cell without any boundary terms.
-/

namespace JabinWang.JFA.TorusCell
open MeasureTheory Set Filter
open scoped ContDiff RealInnerProductSpace ENNReal Topology
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {C : TorusCell V} {dx dv : Measure V} [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure]
  {d : ℕ} {e : OrthonormalBasis (Fin d) ℝ V}
  {q : ℝ → Phase V → ℝ} {K : V → V → V} {X : Point V → V} {S : ℝ → Phase V → V}
  {σ T δ θ M : ℝ}

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem Periodic.slice {E : Type*} {f : Point V → E} (hf : C.Periodic f) (s : ℝ)
    (a : V) (ha : a ∈ C.lattice) : Function.Periodic (fun z => f (s,z)) (a,0) := by
  intro z
  simpa only [Prod.mk_add_mk,add_zero] using hf a ha (s,z)

theorem restrict_velocity {p g : Phase V → ℝ} {v : V}
    (hp : LocallyIntegrable p (dx.prod dv)) (hg : LocallyIntegrable g (dx.prod dv))
    (hw : WeakPartial (dx.prod dv) p g (0,v)) :
    WeakPartial (C.phase dx dv) p g (0,v) := by
  intro ψ hd hs
  let b : V → ℝ := C.region.indicator (fun _ => 1)
  have hm : Measurable b := measurable_const.indicator C.region_open.measurableSet
  have hb : ∀ x, |b x| ≤ 1 := by intro x; unfold b; rw [indicator]; split <;> simp
  have he := (spatial_multiplier hp hg hw hd hs hm hb).zero
  have hi : Integrable (fun z => p z * fderiv ℝ ψ z (0,v)) (dx.prod dv) :=
    hp.integrable_smul_right_of_hasCompactSupport
      ((hd.continuous_fderiv (by simp)).clm_apply continuous_const) (hs.fderiv_apply ℝ _)
  have hj : Integrable (fun z => g z * ψ z) (dx.prod dv) :=
    hg.integrable_smul_right_of_hasCompactSupport hd.continuous hs
  rw [C.phase_eq,eq_neg_iff_add_eq_zero,← integral_add hi.restrict hj.restrict,
    ← integral_indicator C.strip_open.measurableSet]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun z => ?_)) he
  by_cases h : z.1 ∈ C.region <;> simp [b,strip,indicator,h,testDiv]

/-- The W¹,¹ and W¹,∞ assumptions for a periodic reference solution.
One may choose the score arbitrarily on vacuum, subject to periodicity. -/
structure Sobolev (C : TorusCell V) (dx dv : Measure V)
    (q : ℝ → Phase V → ℝ) (X : Point V → V) (S : ℝ → Phase V → V) (T : ℝ) : Prop where
  positive : 0 < T
  path : DensityPath (C.phase dx dv) q T
  space : Measurable X
  score : Measurable (Function.uncurry S)
  periodic : C.Periodic (Function.uncurry q)
  periodicX : C.Periodic X
  periodicS : C.Periodic (Function.uncurry S)
  mass : GradientMass (C.phase dx dv) q X S T
  bounded : ∃ B ≥ 0, ∀ᵐ u ∂cylinder (dx.prod dv) T,
    q u.1 u.2 ≤ B ∧ ‖X u‖ ≤ B ∧ ‖velocityGradient q S u‖ ≤ B
  dxWeak : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ v,
    WeakPartial (dx.prod dv) (q s) (fun z => ⟪X (s,z),v⟫) (v,0)
  dvWeak : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ v,
    WeakPartial (dx.prod dv) (q s) (fun z => q s z * ⟪S s z,v⟫) (0,v)

namespace Sobolev
variable (h : C.Sobolev dx dv q X S T)
include h

omit [BorelSpace V] [FiniteDimensional ℝ V] [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure] in
theorem periodicG : C.Periodic (velocityGradient q S) := by
  intro a ha w
  exact congrArg₂ (· • ·) (h.periodic a ha w) (h.periodicS a ha w)

theorem integrable (s) (hs : s ∈ Icc 0 T) : LocallyIntegrable (q s) (dx.prod dv) :=
  C.local_integrability dx dv (h.periodic.slice s) (h.path.density s hs).integrable

theorem joint : ∀ᵐ s ∂volume.restrict (Icc 0 T), JointVelocity (C.phase dx dv) (q s) (S s) := by
  obtain ⟨_,_,hg⟩ := h.mass
  filter_upwards [h.dvWeak,hg,ae_restrict_mem measurableSet_Icc] with s hw hi hs
  refine ⟨h.score.comp (measurable_const.prodMk measurable_id),fun v =>
    restrict_velocity (h.integrable s hs) ?_ (hw v)⟩
  apply C.local_integrability dx dv
  · intro a ha z
    exact congrArg₂ (· * ·) (h.periodic.slice s a ha z)
      (congrArg (fun u => ⟪u,v⟫) (h.periodicS.slice s a ha z))
  · simpa only [velocityGradient,real_inner_smul_left] using hi.2.1.inner_const (𝕜 := ℝ) v

theorem reference (hs : ScoreBound (C.phase dx dv) q S δ θ T) :
    Reference (C.phase dx dv) Prod.fst q S δ θ T :=
  reference_of_joint h.path.density hs.1 hs.2.1 (h.joint.and hs.2.2)

end Sobolev

end
end JabinWang.JFA.TorusCell
