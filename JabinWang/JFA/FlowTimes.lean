import JabinWang.JFA.FlowEmpirical
import JabinWang.JFA.MovingTimes

/-!
# One probability-one event for all observation times

The null set is independent of the observation time. The time sequence
may even be chosen after fixing a sample in this event.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter Split TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section
namespace VolumeFlow

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {dx dv : Measure V} [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure] [NoAtoms dx]
    {d N : ℕ} {e : OrthonormalBasis (Fin d) ℝ V} {k : V → V}
    {T t δ θ : ℝ} {q : ℝ → Phase V → ℝ} {Y : Point V → V} {S : ℝ → Phase V → V}
    (hk : MemLp k ∞ dx)
    (hq : VlasovReference (dx.prod dv) (convolutionForce k) e q Y S 0 T δ θ)

variable {D : ∀ n, VolumeFlow (iid (dx.prod dv) n)}
    (h : ∀ᶠ n in atTop, (D n).solves (convolutionForce k) T)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ∀ n, Ω → Fin n → Phase V}

def convergesAtAllTimes (D : ∀ n, VolumeFlow (iid (dx.prod dv) n))
    (hq : DensityPath (dx.prod dv) q T) (x : ∀ n, Fin n → Phase V) :=
  ∀ t, ∀ ht : t ∈ Icc 0 T, ∀ s : ℕ → ℝ, (∀ᶠ n in atTop, s n ∈ Icc 0 T) →
    Tendsto s atTop (𝓝 t) →
    let ν := (hq.density t ht).asProbability
    Tendsto (fun n => sampleLaw ν n (((D n).step (s n)).fwd (x n))) atTop (𝓝 ν)

include h hk hq

theorem empirical_all_times {p : ∀ n, (Fin n → Phase V) → ℝ}
    (hp : ∀ᶠ n in atTop, Density (iid (dx.prod dv) n) (p n))
    (hs : ∑' n, particleKL (dx.prod dv) (p n) (q 0) ≠ ∞)
    (hx : ∀ᶠ n in atTop, MeasurePreserving (X n) μ
      (lawOfDensity (iid (dx.prod dv) n) (p n))) :
    ∀ᵐ ω ∂μ, convergesAtAllTimes D hq.path (fun n => X n ω) := by
  haveI : Nonempty (Icc (0:ℝ) T) := ⟨⟨0,left_mem_Icc.mpr hq.positive.le⟩⟩
  obtain ⟨r,hr⟩ := exists_dense_seq (Icc (0:ℝ) T)
  have hd := ae_all_iff.mpr fun i => empirical_ae hk hq (r i).property h hp hs hx
  obtain ⟨l,he,_,hb⟩ := bounded_version hk
  have hc := (hq.change_force he.symm).continuity hb
  let z := fun (ω : Ω) (n : ℕ) (s : ℝ) => ((D n).step s).fwd (X n ω)
  have hu : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ParticleODE (convolutionForce l) (z ω n) T := by
    obtain ⟨a,ha⟩ := eventually_atTop.1 (h.and hx)
    have hv (n : ℕ) : ∀ᵐ ω ∂μ, a ≤ n → ParticleODE (convolutionForce l) (z ω n) T := by
      by_cases hn : a ≤ n
      · obtain ⟨hn',hm⟩ := ha n hn
        have hac : lawOfDensity (iid (dx.prod dv) n) (p n) ≪ iid (dx.prod dv) n :=
          withDensity_absolutelyContinuous _ _
        have hw := hm.quasiMeasurePreserving.ae (hac.ae_le (change_force hn' he.symm))
        exact hw.mono fun _ hw _ => hw
      exact ae_of_all _ fun _ h' => (hn h').elim
    exact (ae_all_iff.mpr hv).mono fun _ hw => eventually_atTop.2 ⟨a,hw⟩
  filter_upwards [hu,hd] with ω hω hv
  intro t ht s hs' hm
  exact empirical_moving hb hω hq.path hc hr hv ht hs' hm

theorem independent_all_times (hx : ∀ᶠ n in atTop,
    MeasurePreserving (X n) μ (iid (laws (dx.prod dv) q 0) n)) :
    ∀ᵐ ω ∂μ, convergesAtAllTimes D hq.path (fun n => X n ω) := by
  have hu := hq.path.density 0 (left_mem_Icc.mpr hq.positive.le)
  refine empirical_all_times hk hq h (p := fun n => productDensity n (q 0))
    (Eventually.of_forall hu.tensor) ?_ ?_
  · simp [hu.tensor_relative]
  · filter_upwards [hx] with n hn
    rwa [hu.tensor_law]

end VolumeFlow


end
end JabinWang.JFA
