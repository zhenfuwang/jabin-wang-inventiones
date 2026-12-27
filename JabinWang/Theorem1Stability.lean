import JabinWang.ReferenceParticles
import JabinWang.RelativeStability

/-!
# Reference stability and uniqueness for Theorem 1
-/

namespace JabinWang

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {d N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {T t σ τ c b : ℝ} {r u s v : ℝ → Cell d → ℝ} {κ : KernelDistribution d}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {P Q : Set ℝ}
  {ρ q : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ} {ν : ℕ → ℝ}

variable (hT : 0 < T) (hτ : 0 < τ) (hc : 0 < c) (hb : 0 < b)
  (a : OrthonormalBasis (Fin d) ℝ E)
  (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
  (hF : BoundedDivergence F f a)
  (hr : TorusReference r T c P) (hp : referenceExponent d ∈ P)
  (heq : CompactFluxEquation κ F r a τ T)
  (hs : TorusReference s T b Q) (hq : referenceExponent d ∈ Q)

include hT hτ hc hb hk hd hF hr hp heq hs hq

/-- Theorem 1 alone suffices when a common particle family is given.
The full external field can be unbounded. Only the first reference
must have strictly positive diffusivity. -/
theorem theorem1_stability_of_particles (hse : CompactFluxEquation κ F s a σ T)
    (hpos : ∀ N, 0 < N → 0 < ν N) (hν : Tendsto ν atTop (𝓝 τ))
    (hsol : ∀ N, 0 < N → EntropySolution (ρ N) a F f κ (ν N) T)
    (h0 : Tendsto (fun N => particleKL (torusVolume d) (ρ N 0) (r 0)) atTop (𝓝 0)) :
    ∃ u v, QuadraticTheorem1 r u a F f κ T τ c P ∧ QuadraticTheorem1 s v a F f κ T σ b Q ∧
      ∀ t ∈ Icc 0 T, densityKL (torusVolume d) (u t) (v t) ≤
        stabilityBound κ τ σ b (FirstOrder.size s T) t
          (densityKL (torusVolume d) (r 0) (s 0)) := by
  obtain ⟨u,hu⟩ := theorem1_quadratic_uniform hT hc a hk hd hF hr hp heq
  obtain ⟨v,hv⟩ := theorem1_quadratic_uniform hT hb a hk hd hF hs hq hse
  exact ⟨u,v,hu,hv,hu.stability_of_particles hv hT hτ hpos hν hsol h0⟩

/-- For bounded F construct the common sequence from the first initial
law. The comparison constant itself is independent of F and div F. -/
theorem theorem1_stability_by_existence (hbound : MemLp F ∞ (torusVolume d))
    (hse : CompactFluxEquation κ F s a σ T) :
    ∃ u v, QuadraticTheorem1 r u a F f κ T τ c P ∧ QuadraticTheorem1 s v a F f κ T σ b Q ∧
      ∀ t ∈ Icc 0 T, densityKL (torusVolume d) (u t) (v t) ≤
        stabilityBound κ τ σ b (FirstOrder.size s T) t
          (densityKL (torusVolume d) (r 0) (s 0)) := by
  obtain ⟨u,hu⟩ := theorem1_quadratic_uniform hT hc a hk hd hF hr hp heq
  obtain ⟨v,hv⟩ := theorem1_quadratic_uniform hT hb a hk hd hF hs hq hse
  obtain ⟨ρ,hsol,_,h0⟩ := hu.product_solutions hT hτ a hk hd hF hbound
  exact ⟨u,v,hu,hv,hu.stability_of_particles hv hT hτ (fun _ _ => hτ)
    tendsto_const_nhds hsol h0⟩

/-- Direct comparison from the two PDEs. The first inequality keeps
the exact time integral of the diffusivity error. The second recovers
the common particle estimate. -/
theorem theorem1_reference_bound (hse : CompactFluxEquation κ F s a σ T) :
    ∃ u v, QuadraticTheorem1 r u a F f κ T τ c P ∧ QuadraticTheorem1 s v a F f κ T σ b Q ∧
      ∀ t ∈ Icc 0 T,
        let D := densityKL (torusVolume d) (r 0) (s 0)
        let B := RelativeFlow.bound κ τ σ b (FirstOrder.size s T) t D
        densityKL (torusVolume d) (u t) (v t) ≤ B ∧
          B ≤ stabilityBound κ τ σ b (FirstOrder.size s T) t D := by
  obtain ⟨u,hu⟩ := theorem1_quadratic_uniform hT hc a hk hd hF hr hp heq
  obtain ⟨v,hv⟩ := theorem1_quadratic_uniform hT hb a hk hd hF hs hq hse
  exact ⟨u,v,hu,hv,RelativeFlow.comparison hu hv hT hτ a.orthonormal hk hd hF hp hq⟩

/-- The particle stability bound for regular solutions holds with the
same bounded divergence assumption on F as in Theorem 1. -/
theorem theorem1_stability (hse : CompactFluxEquation κ F s a σ T) :
    ∃ u v, QuadraticTheorem1 r u a F f κ T τ c P ∧ QuadraticTheorem1 s v a F f κ T σ b Q ∧
      ∀ t ∈ Icc 0 T, densityKL (torusVolume d) (u t) (v t) ≤
        stabilityBound κ τ σ b (FirstOrder.size s T) t
          (densityKL (torusVolume d) (r 0) (s 0)) := by
  obtain ⟨u,v,hu,hv,h⟩ := theorem1_reference_bound hT hτ hc hb a hk hd hF hr hp heq hs hq hse
  exact ⟨u,v,hu,hv,fun t ht => (h t ht).1.trans (h t ht).2⟩

/-- Uniqueness in the regular reference class. Arbitrary representatives
agree almost everywhere. Continuous inputs agree up to both endpoints. -/
theorem theorem1_uniqueness (hse : CompactFluxEquation κ F s a τ T)
    (hinit : r 0 =ᵐ[torusVolume d] s 0) :
    (∀ᵐ t ∂volume.restrict (Icc 0 T), r t =ᵐ[volume] s t) ∧
    (ContinuousOn (Function.uncurry r) (Icc 0 T ×ˢ univ) →
      ContinuousOn (Function.uncurry s) (Icc 0 T ×ˢ univ) → EqOn r s (Icc 0 T)) := by
  obtain ⟨u,v,hu,hv,h⟩ :=
    theorem1_stability hT hτ hc hb a hk hd hF hr hp heq hs hq hse
  have he := hu.toReferenceVersion.uniqueness_of_bound hv.toReferenceVersion hT.le hinit h
  refine ⟨hu.toReferenceVersion.raw_eq hv.toReferenceVersion he, fun hr' hs' => ?_⟩
  exact (hu.eq_of_continuous hT hr' hu.agree).symm.trans
    (he.trans (hv.eq_of_continuous hT hs' hv.agree))

end JabinWang
