import JabinWang.JFA.PDEComparison
import JabinWang.JFA.Kernel

/-!
# Replacing a convolution kernel on a null set

The phase volume is generally infinite. Distinct coordinate pairs are
absolutely continuous with respect to the two-site volume. No arbitrary
normalization of the phase volume is needed for this fact.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

theorem projects_pair {Y : Type*} [MeasurableSpace Y] (m : Measure Y)
    [SigmaFinite m] {N : ℕ} {i j : Fin N} (hn : j ≠ i) :
    Measure.QuasiMeasurePreserving (fun y : Fin N → Y => (y i,y j)) (iid m N) (m.prod m) := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨s,rfl⟩ := Fin.exists_succAbove_eq hn
    have hh := Measure.quasiMeasurePreserving_eval (fun _ : Fin n => m) s
    have hp : Measure.QuasiMeasurePreserving (Prod.map (@id Y) (Function.eval s))
        (m.prod (iid m n)) (m.prod m) := by
      refine ⟨measurable_id.prodMap hh.measurable,?_⟩
      rw [← Measure.map_prod_map _ _ measurable_id hh.measurable,Measure.map_id]
      exact Measure.AbsolutelyContinuous.rfl.prod hh.absolutelyContinuous
    exact hp.comp (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => m) i).quasiMeasurePreserving

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {k l : V → V} {dx dv : Measure V} [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure]
  {d N : ℕ} {e : OrthonormalBasis (Fin d) ℝ V} {σ T δ θ : ℝ}

def convolutionForce (k : V → V) (x y : V) := k (x-y)

variable (he : k =ᵐ[dx] l)
include he

omit [dv.IsAddHaarMeasure] in
theorem meanDrift_congr (dv : Measure V) (p : ℝ → Phase V → ℝ) :
    meanDrift (dx.prod dv) Prod.fst (convolutionForce k) p =
      meanDrift (dx.prod dv) Prod.fst (convolutionForce l) p := by
  funext s z
  have hp : Measure.QuasiMeasurePreserving Prod.fst (laws (dx.prod dv) p s) dx :=
    Measure.quasiMeasurePreserving_fst.mono_left (withDensity_absolutelyContinuous _ _)
  exact field_congr hp he _

theorem particleDrift_congr (N : ℕ) :
    ∀ᵐ z ∂iid (dx.prod dv) N, ∀ t : ℝ,
      particleDrift Prod.fst (convolutionForce k) N t z =
        particleDrift Prod.fst (convolutionForce l) N t z := by
  have ha : ∀ i j : Fin N, ∀ᵐ z ∂iid (dx.prod dv) N,
      j ≠ i → k ((z i).1 - (z j).1) = l ((z i).1 - (z j).1) := by
    intro i j
    by_cases hn : j = i
    · exact ae_of_all _ fun _ hj => (hj hn).elim
    have hπ : Measure.QuasiMeasurePreserving Prod.fst (dx.prod dv) dx :=
      Measure.quasiMeasurePreserving_fst
    exact ((projects_pair _ hn).ae (pair_congr hπ he)).mono fun _ h _ => h
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (ha i))] with z hz
  intro t
  funext i
  unfold particleDrift
  exact congrArg (fun v : V => (N:ℝ)⁻¹ • v)
    (Finset.sum_congr rfl fun j hj => hz i j (Finset.mem_erase.mp hj).1)

omit [dv.IsAddHaarMeasure] in
theorem VlasovReference.change_force {q : ℝ → Phase V → ℝ}
    {X : Point V → V} {S : ℝ → Phase V → V}
    (h : VlasovReference (dx.prod dv) (convolutionForce k) e q X S σ T δ θ) :
    VlasovReference (dx.prod dv) (convolutionForce l) e q X S σ T δ θ := by
  refine ⟨h.positive,h.diffusion,h.path,h.space,h.score,h.mass,h.bounded,h.dx,h.dv,
    h.exponential,?_⟩
  rw [← meanDrift_congr he dv q]
  exact h.equation

omit [dv.IsAddHaarMeasure] in
theorem VlasovData.change_force {p : ℝ → Phase V → ℝ} {U : ℝ → Phase V → V}
    (h : VlasovData (dx.prod dv) (convolutionForce k) e p U σ T) :
    VlasovData (dx.prod dv) (convolutionForce l) e p U σ T := by
  unfold VlasovData
  rw [← meanDrift_congr he dv p]
  exact h

theorem LiouvilleData.change_force {p : ℝ → (Fin N → Phase V) → ℝ}
    {U : ℝ → (Fin N → Phase V) → Fin N → V}
    (h : LiouvilleData (dx.prod dv) (convolutionForce k) e p U σ T) :
    LiouvilleData (dx.prod dv) (convolutionForce l) e p U σ T := by
  refine ⟨h.path,h.score,?_,h.entropy⟩
  intro ψ hd hs hG t ht
  refine (h.equation ψ hd hs hG t ht).trans (integral_congr_ae ?_)
  have hp : Measure.QuasiMeasurePreserving Prod.snd (flow (iid (dx.prod dv) N) p t)
      (iid (dx.prod dv) N) := Measure.quasiMeasurePreserving_snd.mono_left (flow_ac _ _ _)
  filter_upwards [hp.ae (particleDrift_congr he N)] with w hw
  unfold kineticOp
  rw [hw w.1]

end
end JabinWang.JFA
