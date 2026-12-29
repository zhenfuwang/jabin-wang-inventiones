import JabinWang.JFA.LiftedCancellation
import JabinWang.JFA.TorusRepresentative

/-!
# Derivation of the strong periodic equation

All assumptions on the original solution are spatial Sobolev bounds,
the score bound and the second-order equation on compact tests. No
continuity in time or smooth representative is required as input.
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

namespace VlasovReference
variable (h : C.VlasovReference dx dv K e q X S σ T δ θ)
include h

theorem local_transport (hK : BoundedForce K M) :
    LocallyIntegrable (transportTerm (meanDrift (C.phase dx dv) Prod.fst K q) X (velocityGradient q S))
      (cylinder (dx.prod dv) T) := by
  haveI : IsLocallyFiniteMeasure (cylinder (dx.prod dv) T) := by unfold cylinder; infer_instance
  obtain ⟨B,hB,hb⟩ := h.bounded
  let A := max B M
  have hu : B ≤ A := le_max_left _ _
  have hc : Continuous (fun w : Point V => A * ‖w.2.2‖ + A*A) :=
    (continuous_const.mul continuous_snd.snd.norm).add continuous_const
  have hm : Measurable (transportTerm (meanDrift (C.phase dx dv) Prod.fst K q) X (velocityGradient q S)) :=
    (continuous_inner.measurable.comp (h.space.prodMk measurable_snd.snd)).add
      (continuous_inner.measurable.comp
        (h.gradient_measurable.prodMk (hK.mean_measurable h.path.measurable)))
  refine hc.locallyIntegrable.mono hm.aestronglyMeasurable ?_
  filter_upwards [hb,cylinder_time (dx.prod dv) T] with w hw ht
  have ha := (hK.meanDrift_bound (q := q) measurable_fst (h.path.density w.1 ht)).1 w.2
  exact transport_estimate (a := meanDrift (C.phase dx dv) Prod.fst K q) (X := X) (G := velocityGradient q S)
    (hB.trans hu) (hw.2.1.trans hu) (hw.2.2.trans hu) (ha.trans (le_max_right _ _))

theorem local_component (i : Fin d) :
    LocallyIntegrable (fun u => ⟪e i,velocityGradient q S u⟫) (cylinder (dx.prod dv) T) := by
  haveI : IsLocallyFiniteMeasure (cylinder (dx.prod dv) T) := by unfold cylinder; infer_instance
  obtain ⟨B,hB,hb⟩ := h.bounded
  have hm : Measurable (fun u => ⟪e i,velocityGradient q S u⟫) :=
    continuous_inner.measurable.comp (measurable_const.prodMk h.gradient_measurable)
  refine (locallyIntegrable_const B).mono hm.aestronglyMeasurable (hb.mono fun u hu => ?_)
  refine (norm_inner_le_norm _ _).trans ?_
  rw [e.norm_eq_one,one_mul,Real.norm_of_nonneg hB]
  exact hu.2.2

theorem strong (hK : BoundedForce K M) : C.Strong dx dv K e q X S σ T δ θ := by
  refine ⟨h.toSobolev,h.diffusion,h.exponential,h.continuity hK,?_⟩
  intro ψ hd hs hu
  let a := meanDrift (C.phase dx dv) Prod.fst K q
  let G := velocityGradient q S
  let A := fun u : Point V => q u.1 u.2 * fderiv ℝ ψ u (1,0,0)
  let R := fun u : Point V => transportTerm a X G u * ψ u
  let B := fun i (u : Point V) => ⟪e i,G u⟫ * fderiv ℝ ψ u (0,0,e i)
  have hi (v : Point V) := (hd.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
  have hf : Integrable A (cylinder (dx.prod dv) T) :=
    h.local_density.integrable_smul_right_of_hasCompactSupport
      (hi _) (hs.fderiv_apply ℝ _)
  have ht : Integrable R (cylinder (dx.prod dv) T) :=
    (h.local_transport hK).integrable_smul_right_of_hasCompactSupport hd.continuous hs
  have hb i : Integrable (B i) (cylinder (dx.prod dv) T) :=
    (h.local_component i).integrable_smul_right_of_hasCompactSupport (hi _) (hs.fderiv_apply ℝ _)
  have he : Vanishes (cylinder (dx.prod dv) T)
      (fun w => q w.1 w.2 * kineticOp (single V) e (singleScore a) σ ψ w) := by
    refine ⟨h.tested hK hd hs,?_⟩
    have h0 (z : Phase V) : ψ (0,z) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hz => (lt_irrefl (0:ℝ)) (hu hz).1.1
    have h1 (z : Phase V) : ψ (T,z) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hz => (lt_irrefl T) (hu hz).1.2
    have hh := h.pairing_eq hd hs (right_mem_Icc.mpr h.positive.le)
    simp only [pairing,h0,h1,integral_zero,sub_zero] at hh
    exact hh.symm
  simp_rw [second_order_expansion e q X G a σ ψ] at he
  exact interior_identity (σ := σ)
    (Z := fun w => transportDiv q X G a ψ w + σ * laplaceDiv e q G ψ w)
    hf ht hb (h.cancellation hK hd hs) he

end VlasovReference

end
end JabinWang.JFA.TorusCell
