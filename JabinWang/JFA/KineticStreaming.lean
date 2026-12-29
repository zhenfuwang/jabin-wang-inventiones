import JabinWang.JFA.StreamCharts
import JabinWang.JFA.AdjacentCells

/-!
# Free streaming in both geometries for both particle systems
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {d N : ℕ}
    {K : V → V → V} {M : ℝ}

theorem single_inertial (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    Inertial (single V) := by
  intro h y
  simp [single]

theorem particles_inertial (N : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    Inertial (particles N V) := by
  intro h y
  funext i
  simp [particles]

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    (C : TorusCell V) (dx dv : Measure V) [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure]
    (e : OrthonormalBasis (Fin d) ℝ V) (τ : ℝ) (hK : BoundedForce K M) (hn : 0 < N)

theorem flat_vlasov : Streaming (single V) (.free _)
    (vlasov (flat dx) dv e τ hK).rule := by
  refine ⟨single_inertial _,fun ψ _ _ => Eventually.of_forall fun h t =>
    ae_of_all _ fun y => congrArg (fun z => ψ (t,z)) ?_⟩
  exact Prod.ext rfl (by simp [single]; rfl)

theorem flat_liouville : Streaming (particles N V) (.free _)
    (liouville (flat dx) dv e τ hn hK).rule := by
  refine ⟨particles_inertial _ _,fun ψ _ _ => Eventually.of_forall fun h t =>
    ae_of_all _ fun y => congrArg (fun z => ψ (t,z)) ?_⟩
  funext i
  exact Prod.ext rfl (by simp [particles]; rfl)

theorem cell_vlasov : Streaming (single V) C.faces
    (vlasov (periodic C dx) dv e τ hK).rule := by
  refine ⟨single_inertial _,fun ψ hs hg => ?_⟩
  let S : Set (Phase V) := Prod.fst ⁻¹' C.closed
  have hS : IsClosed S := C.closed_isClosed.preimage continuous_fst
  have hb (z) (hz : z ∈ S) : ‖z‖ ≤ max C.size ‖(single V).move z 0‖ := by
    rw [Prod.norm_def,Prod.norm_def]
    exact max_le_max (C.bounded hz).le (le_max_left _ _)
  have hm : ∀ᵐ y ∂C.phase dx dv, y ∈ S := by
    rw [C.phase_eq]
    exact (ae_restrict_mem C.strip_open.measurableSet).mono fun _ hy => C.region_closed hy.1
  filter_upwards [wrapped_step (single_inertial V) hS (W := C.wrap) (fun _ => rfl) hb hs
    (fun _ hy => lift_germ hg C.shifts_finite (C.wrap_near hy))] with h hh
  intro t
  filter_upwards [hm] with y hy
  refine Eq.trans ?_ (hh t y hy)
  exact congrArg (fun z => ψ (t,z)) (Prod.ext rfl (by simp [TorusCell.wrap,single]; rfl))

theorem cell_liouville : Streaming (particles N V) (C.jointFaces N)
    (liouville (periodic C dx) dv e τ hn hK).rule := by
  refine ⟨particles_inertial _ _,fun ψ hs hg => ?_⟩
  let S := {y : Fin N → Phase V | ∀ i, (y i).1 ∈ C.closed}
  have hS : IsClosed S := by
    unfold S
    rw [setOf_forall]
    exact isClosed_iInter fun i => C.closed_isClosed.preimage (continuous_apply i).fst
  have hb (z) (hz : z ∈ S) : ‖z‖ ≤ max C.size ‖(particles N V).move z 0‖ := by
    refine (pi_norm_le_iff_of_nonneg (le_max_of_le_right (norm_nonneg _))).mpr fun i => ?_
    rw [Prod.norm_def]
    exact max_le_max (C.bounded (hz i)).le
      (le_trans (show ‖(z i).2‖ ≤ ‖(particles N V).move z 0 i‖ by
        rw [Prod.norm_def]; exact le_max_left _ _) (norm_le_pi_norm _ i))
  have hm : ∀ᵐ y ∂iid (C.phase dx dv) N, y ∈ S := by
    have hf : ∀ᵐ z ∂C.phase dx dv, z.1 ∈ C.closed := by
      rw [C.phase_eq]
      exact (ae_restrict_mem C.strip_open.measurableSet).mono fun _ hy => C.region_closed hy.1
    exact ae_all_iff.mpr fun i =>
      (Measure.quasiMeasurePreserving_eval (fun _ => C.phase dx dv) i).ae hf
  let W := fun z : Fin N → Phase V => fun i => C.wrap (z i)
  filter_upwards [wrapped_step (particles_inertial N V) hS (W := W) (fun _ => rfl) hb hs
    (fun _ hy => lift_germ hg (Set.Finite.pi fun _ => C.shifts_finite)
      (C.joint_near hy))] with h hh
  intro t
  filter_upwards [hm] with y hy
  refine Eq.trans ?_ (hh t y hy)
  refine congrArg (fun z => ψ (t,z)) ?_
  funext i
  exact Prod.ext rfl (by simp [W,TorusCell.wrap,particles]; rfl)


end
end JabinWang.JFA.Split
