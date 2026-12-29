import JabinWang.JFA.TransportLimit
import JabinWang.JFA.FlowLiouville

/-!
# The full sequence for deterministic volume-preserving particle flows

Starting particles are independent within each system, or more generally
have summable normalized initial entropies. No independence between systems
is assumed. Existence of a volume-preserving flow is a separate hypothesis.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter Split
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
    (ht : t ∈ Icc 0 T)

include hk hq ht

theorem comparison {D : VolumeFlow (iid (dx.prod dv) N)}
    (h : D.solves (convolutionForce k) T) (hn : 0 < N) :
    TransportBound (D.step t) (q 0) (q t) (Real.exp (rate (eLpNorm k ∞ dx).toReal δ θ * t)) := by
  intro p hp hi hf
  have hw := liouville_ae h e hk hn hq.positive.le hp hi
  have hz : particleKL (dx.prod dv) (D.path p 0) (q 0) ≠ ∞ := by rwa [D.initial]
  have he := theorem2_finite_ae hk hq hn hw hz ht
  rw [D.initial] at he
  exact he

theorem empirical_tail {D : VolumeFlow (iid (dx.prod dv) N)}
    (h : D.solves (convolutionForce k) T) (hn : 0 < N)
    {φ : Phase V → ℝ} (hm : Measurable φ) (hb : ∀ z, |φ z| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    let L := Real.exp (rate (eLpNorm k ∞ dx).toReal δ θ * t)
    let μ := laws (dx.prod dv) q
    iid (μ 0) N {x | ε ≤ |empiricalGap (μ t) φ ((D.step t).fwd x)|} ≤
      ENNReal.ofReal (Real.exp (2 + Real.sqrt 2/L - N * (ε^2 / (4*L)))) :=
  (comparison hk hq ht h hn).empirical hn
    (hq.path.density 0 (left_mem_Icc.mpr hq.positive.le)) (hq.path.density t ht)
    (Real.exp_pos _) hm hb hε

variable {D : ∀ n, VolumeFlow (iid (dx.prod dv) n)}
    (h : ∀ᶠ n in atTop, (D n).solves (convolutionForce k) T)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ∀ n, Ω → Fin n → Phase V}

include h

theorem empirical_ae {p : ∀ n, (Fin n → Phase V) → ℝ}
    (hp : ∀ᶠ n in atTop, Density (iid (dx.prod dv) n) (p n))
    (hs : ∑' n, particleKL (dx.prod dv) (p n) (q 0) ≠ ∞)
    (hx : ∀ᶠ n in atTop, MeasurePreserving (X n) μ
      (lawOfDensity (iid (dx.prod dv) n) (p n))) :
    let ν := (hq.path.density t ht).asProbability
    ∀ᵐ ω ∂μ, Tendsto (fun n => sampleLaw ν n (((D n).step t).fwd (X n ω))) atTop (𝓝 ν) := by
  have hu := hq.path.density 0 (left_mem_Icc.mpr hq.positive.le)
  refine transport_ae (D := fun n => (D n).step t) ?_
    (Real.exp_pos (rate (eLpNorm k ∞ dx).toReal δ θ * t)) hu (hq.path.density t ht) hp hs hx
  filter_upwards [h,eventually_gt_atTop 0] with n hn hn'
  exact comparison hk hq ht hn hn'

theorem independent_ae (hx : ∀ᶠ n in atTop,
    MeasurePreserving (X n) μ (iid (laws (dx.prod dv) q 0) n)) :
    let ν := (hq.path.density t ht).asProbability
    ∀ᵐ ω ∂μ, Tendsto (fun n => sampleLaw ν n (((D n).step t).fwd (X n ω))) atTop (𝓝 ν) := by
  have hu := hq.path.density 0 (left_mem_Icc.mpr hq.positive.le)
  refine empirical_ae hk hq ht h (p := fun n => productDensity n (q 0))
    (Eventually.of_forall hu.tensor) ?_ ?_
  · simp [hu.tensor_relative]
  · filter_upwards [hx] with n hn
    rwa [hu.tensor_law]

end VolumeFlow


end
end JabinWang.JFA
