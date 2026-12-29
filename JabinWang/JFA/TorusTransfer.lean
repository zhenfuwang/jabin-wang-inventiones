import JabinWang.JFA.TorusTheorem2
import JabinWang.JFA.LiftedStrong
import JabinWang.JFA.KernelTransfer

/-!
# Null-set changes to a kernel in periodic kinetic equations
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

variable {k l : V → V} {N : ℕ} (he : k =ᵐ[dx] l)
include he

theorem mean_congr (C : TorusCell V) (p : ℝ → Phase V → ℝ) :
    meanDrift (C.phase dx dv) Prod.fst (convolutionForce k) p =
      meanDrift (C.phase dx dv) Prod.fst (convolutionForce l) p := by
  funext s z
  have hp : Measure.QuasiMeasurePreserving Prod.fst (laws (C.phase dx dv) p s) dx :=
    Measure.quasiMeasurePreserving_fst.mono_left
      ((withDensity_absolutelyContinuous _ _).trans (C.phase_ac dx dv))
  exact field_congr hp he _

theorem VlasovReference.change_force
    (h : C.VlasovReference dx dv (convolutionForce k) e q X S σ T δ θ) :
    C.VlasovReference dx dv (convolutionForce l) e q X S σ T δ θ := by
  refine ⟨h.toSobolev,h.diffusion,h.exponential,?_⟩
  rw [← C.mean_congr he q]
  exact h.equation

theorem VlasovData.change_force {p : ℝ → Phase V → ℝ} {U : ℝ → Phase V → V}
    (h : C.VlasovData dx dv (convolutionForce k) e p U σ T) :
    C.VlasovData dx dv (convolutionForce l) e p U σ T := by
  unfold VlasovData
  rw [← C.mean_congr he p]
  exact h

theorem LiouvilleData.change_force {p : ℝ → (Fin N → Phase V) → ℝ}
    {U : ℝ → (Fin N → Phase V) → Fin N → V}
    (h : C.LiouvilleData dx dv (convolutionForce k) e p U σ T) :
    C.LiouvilleData dx dv (convolutionForce l) e p U σ T := by
  refine ⟨h.path,h.score,?_,h.entropy⟩
  intro ψ hd hs hG t ht
  refine (h.equation ψ hd hs hG t ht).trans (integral_congr_ae ?_)
  have hp : Measure.QuasiMeasurePreserving Prod.snd (flow (iid (C.phase dx dv) N) p t)
      (iid (dx.prod dv) N) :=
    (Measure.quasiMeasurePreserving_snd.mono_left
      (flow_ac (iid (C.phase dx dv) N) p t)).mono_right (C.joint_ac dx dv N)
  filter_upwards [hp.ae (particleDrift_congr he N)] with w hw
  unfold kineticOp
  rw [hw w.1]

end
end JabinWang.JFA.TorusCell
