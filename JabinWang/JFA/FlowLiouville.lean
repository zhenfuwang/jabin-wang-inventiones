import JabinWang.JFA.FlowTrace
import JabinWang.JFA.Euclidean

/-!
# The Liouville density of a deterministic volume-preserving flow

Almost every initial configuration follows the particle ODE. The
conclusion applies to any density with finite absolute entropy, including
a density obtained by conditioning on an event at a later time.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter Split
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section

namespace VolumeFlow

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {T t M : ℝ} {N d : ℕ} {z : ℝ → Fin N → Phase V} {K : V → V → V}
    {ψ : ℝ × (Fin N → Phase V) → ℝ} {e : OrthonormalBasis (Fin d) ℝ V}

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {m : Measure (Phase V)} [SigmaFinite m] {p : (Fin N → Phase V) → ℝ}

theorem liouville {D : VolumeFlow (iid m N)} (h : D.solves K T)
    (e : OrthonormalBasis (Fin d) ℝ V) (hK : BoundedForce K M)
    (hn : 0 < N) (hT : 0 ≤ T) (hp : Density (iid m N) p)
    (hi : Integrable (Split.boltz p) (iid m N)) :
    LiouvilleData m K e (D.path p) 0 0 T := by
  have hd := D.density hp T
  have hu : FluxScore (particles N V) (iid m N) (D.path p) 0 0 T :=
    ⟨fun _ => measurable_const,fun h' => (lt_irrefl _ h').elim⟩
  have he := D.entropy hp hi (ι := Fin N) (V := V) T
  refine ⟨hd,hu,?_,he⟩
  intro ψ hψ hc _ t ht
  have hm (i : Fin N) : Measurable (fun w : ℝ × (Fin N → Phase V) =>
      particleDrift Prod.fst K N w.1 w.2 i) :=
    (hK.particleDrift_measurable measurable_fst 0 i).comp measurable_snd
  have hg := hu.growth (frame_particles N V) hd hT hK.nonneg le_rfl hm
    (fun s _ => hK.particleDrift_le Prod.fst hn s) he.fisher
  refine integral_eq h hp hψ hc ht ?_
  have ha := compact_direction (hu.velocity hm)
    (hg.mono_measure (flow_mono _ _ ht.2)) hψ hc
  unfold kineticOp
  simpa only [zero_mul,add_zero,Coordinates.velocity,zero_smul,sub_zero] using ha

theorem ae_time {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SigmaFinite ν]
    (D : VolumeFlow ν) {P : Y → Prop} (hp : ∀ᵐ y ∂ν, P y) (T : ℝ) :
    ∀ᵐ y ∂ν, ∀ᵐ s ∂volume.restrict (Icc 0 T), P ((D.step s).fwd y) := by
  obtain ⟨A,hA,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  have ha : ∀ᵐ y ∂ν, y ∉ A := by simpa [ae_iff] using hz
  have hs : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ᵐ y ∂ν, (D.step s).fwd y ∉ A :=
    ae_of_all _ fun s => (D.step s).mp.quasiMeasurePreserving.ae ha
  have ht := (Measure.ae_ae_comm (p := fun s y => (D.step s).fwd y ∉ A)
    (hm.compl.preimage D.forward)).mp hs
  exact ht.mono fun _ hy => hy.mono fun _ h => Classical.byContradiction fun h' => h (hA h')

variable {dx dv : Measure V} [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure]
    {k l : V → V} {D : VolumeFlow (iid (dx.prod dv) N)}

theorem change_force (h : D.solves (convolutionForce k) T) (he : k =ᵐ[dx] l) :
    D.solves (convolutionForce l) T := by
  filter_upwards [h,D.ae_time (particleDrift_congr he N) T] with y hy ht
  refine ⟨hy.lip,fun i => ?_⟩
  filter_upwards [ht,hy.derivative i] with s hs hd
  rw [← hs s]
  exact hd

theorem liouville_ae [NoAtoms dx] (h : D.solves (convolutionForce k) T)
    (e : OrthonormalBasis (Fin d) ℝ V) (hk : MemLp k ∞ dx) (hn : 0 < N) (hT : 0 ≤ T)
    (hp : Density (iid (dx.prod dv) N) p)
    (hi : Integrable (Split.boltz p) (iid (dx.prod dv) N)) :
    LiouvilleData (dx.prod dv) (convolutionForce k) e (D.path p) 0 0 T := by
  obtain ⟨l,he,_,hb⟩ := bounded_version hk
  exact (liouville (change_force h he.symm) e hb hn hT hp hi).change_force he

end VolumeFlow


end
end JabinWang.JFA
