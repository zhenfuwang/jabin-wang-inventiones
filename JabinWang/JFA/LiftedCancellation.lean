import JabinWang.JFA.LiftedEquation

/-!
# Removing the spatial divergences on the lift

Both the streaming and acceleration identities are local, so no
summability in the full position space is necessary. The velocity
Laplacian is integrated by parts once.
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

def laplaceDiv (e : OrthonormalBasis (Fin d) ℝ V) (q : ℝ → Phase V → ℝ)
    (G : Point V → V) (ψ : Point V → ℝ) (u : Point V) :=
  ∑ j, (q u.1 u.2 * velocityTest (single V) () (e j)
      (velocityTest (single V) () (e j) ψ) u +
    ⟪e j,G u⟫ * fderiv ℝ ψ u (0,0,e j))

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem second_order_expansion (e : OrthonormalBasis (Fin d) ℝ V) (q : ℝ → Phase V → ℝ)
    (X G : Point V → V) (a : ℝ → Phase V → V) (σ : ℝ) (ψ : Point V → ℝ) (u : Point V) :
    q u.1 u.2 * kineticOp (single V) e (singleScore a) σ ψ u =
    q u.1 u.2 * fderiv ℝ ψ u (1,0,0) +
      (transportDiv q X G a ψ u + σ * laplaceDiv e q G ψ u) -
      (transportTerm a X G u * ψ u +
        σ * ∑ i, ⟪e i,G u⟫ * fderiv ℝ ψ u (0,0,e i)) := by
  have he : ((1:ℝ),(single V).move u.2 (singleScore a u.1 u.2)) =
      ((1:ℝ), (0:V), (0:V)) + (0,u.2.2,a u.1 u.2) := by simp [single,singleScore]
  rw [kineticOp,he,map_add,laplacianTest,Fintype.sum_unique,laplaceDiv,
    Finset.sum_add_distrib,← Finset.mul_sum,transportDiv]
  change q u.1 u.2 * (_ + σ * ∑ j, velocityTest (single V) () (e j)
      (velocityTest (single V) () (e j) ψ) u) = _
  ring

variable {ψ : Point V → ℝ}

omit [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure] in
theorem laplace_vanishes {s : ℝ} (e : OrthonormalBasis (Fin d) ℝ V)
    (hq : LocallyIntegrable (q s) (dx.prod dv))
    (hg : LocallyIntegrable (fun z => velocityGradient q S (s,z)) (dx.prod dv))
    (hv : ∀ v, WeakPartial (dx.prod dv) (q s) (fun z => ⟪velocityGradient q S (s,z),v⟫) (0,v))
    (hd : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) :
    Vanishes (dx.prod dv) (fun z => laplaceDiv e q (velocityGradient q S) ψ (s,z)) := by
  unfold laplaceDiv
  apply Vanishes.sum
  intro i
  let φ := velocityTest (single V) () (e i) ψ
  have hφ : ContDiff ℝ ∞ φ := velocityTest_smooth _ _ _ hd
  have hc : HasCompactSupport φ := velocityTest_compact _ _ _ hs
  have hi : LocallyIntegrable (fun z => ⟪velocityGradient q S (s,z),e i⟫) (dx.prod dv) := by
    simpa only [real_inner_comm (e i)] using inner_local hg (e i)
  have hz := weak_div hq hi (hv (e i))
    (show ContDiff ℝ ∞ (fun z => φ (s,z)) from hφ.comp (contDiff_const.prodMk contDiff_id))
    (slice_compact hc s)
  unfold testDiv at hz
  simp only [slice_derivative hφ,real_inner_comm (e i)] at hz
  exact hz

theorem VlasovReference.cancellation (h : C.VlasovReference dx dv K e q X S σ T δ θ)
    (hK : BoundedForce K M) (hd : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) :
    ∀ᵐ s ∂volume.restrict (Icc 0 T), Vanishes (dx.prod dv)
      (fun z => transportDiv q X (velocityGradient q S) (meanDrift (C.phase dx dv) Prod.fst K q)
        ψ (s,z) + σ * laplaceDiv e q (velocityGradient q S) ψ (s,z)) := by
  obtain ⟨B,hB,hb⟩ := h.bounded
  filter_upwards [ae_restrict_mem measurableSet_Icc,Measure.ae_ae_of_ae_prod hb,h.dxWeak,h.dvWeak]
    with s ht hi hx hv
  have hq := h.integrable s ht
  haveI : IsProbabilityMeasure (laws (C.phase dx dv) q s) := (h.path.density s ht).probability
  have hX : LocallyIntegrable (fun z => X (s,z)) (dx.prod dv) :=
    (locallyIntegrable_const B).mono
      (h.space.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (hi.mono fun _ hh => hh.2.1.trans (le_abs_self _))
  have hG : LocallyIntegrable (fun z => velocityGradient q S (s,z)) (dx.prod dv) :=
    (locallyIntegrable_const B).mono
      (h.gradient_measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (hi.mono fun _ hh => hh.2.2.trans (le_abs_self _))
  have hg (v) : WeakPartial (dx.prod dv) (q s)
      (fun z => ⟪velocityGradient q S (s,z),v⟫) (0,v) := by
    simpa only [velocityGradient,real_inner_smul_left] using hv v
  have hd' : ContDiff ℝ ∞ (fun z => ψ (s,z)) := hd.comp (contDiff_const.prodMk contDiff_id)
  have ha := transport_div e hq hX hG hx hg hd' (slice_compact hs s)
    (hK.field_measurable (μ := laws (C.phase dx dv) q s) measurable_fst) (hK.field_le _)
  simp only [slice_derivative hd] at ha
  have hl := laplace_vanishes e hq hG hg hd hs
  exact ha.add ⟨hl.integrable.const_mul _,by rw [integral_const_mul,hl.zero,mul_zero]⟩

end
end JabinWang.JFA.TorusCell
