import JabinWang.InviscidProductFamily
import JabinWang.Theorem2Closed

/-!
# Entropy comparison and uniqueness for the weak reference class of Theorem 2
-/

namespace JabinWang

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {d N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {T t σ τ c b : ℝ} {r u s v : ℝ → Cell d → ℝ} {κ : KernelDistribution d}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {P Q : Set ℝ}
  {ρ q : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ} {ν : ℕ → ℝ}

open Inviscid

variable {K : Fin d → Cell d → ℝ} {D : Cell d → ℝ}
  {A L M U G R M' U' G' J J' B B' C C' : ℝ}

/-- For continuous inputs all estimates hold for the input representatives. -/
theorem Inviscid.Stability.continuous (h : Stability u v M U G R σ τ T)
    (hu : ReferenceVersion r u T c) (hv : ReferenceVersion s v T b) (hT : 0 < T)
    (hr : ContinuousOn (Function.uncurry r) (Icc 0 T ×ˢ univ))
    (hs : ContinuousOn (Function.uncurry s) (Icc 0 T ×ˢ univ)) :
    Stability r s M U G R σ τ T := by
  have he (t) (ht : t ∈ Icc 0 T) :
      densityKL (torusVolume d) (u t) (v t) = densityKL (torusVolume d) (r t) (s t) := by
    rw [hu.eq_of_continuous hT hr hu.agree ht,hv.eq_of_continuous hT hs hv.agree ht]
  constructor
  · intro t ht
    rw [← he t ht,← he 0 (left_mem_Icc.mpr hT.le)]
    exact h.linear t ht
  · intro hz t ht
    rw [← he t ht,← he 0 (left_mem_Icc.mpr hT.le)]
    exact h.quadratic hz t ht

/-- Uniqueness for the original densities, including the inviscid case. -/
theorem Inviscid.Stability.uniqueness (h : Stability u v M U G R τ τ T)
    (hu : ReferenceVersion r u T c) (hv : ReferenceVersion s v T b)
    (hT : 0 < T) (h0 : r 0 =ᵐ[torusVolume d] s 0) :
    (∀ᵐ t ∂volume.restrict (Icc 0 T), r t =ᵐ[volume] s t) ∧
    (ContinuousOn (Function.uncurry r) (Icc 0 T ×ˢ univ) →
      ContinuousOn (Function.uncurry s) (Icc 0 T ×ˢ univ) → EqOn r s (Icc 0 T)) := by
  have he := h.unique hu hv hT.le h0
  exact ⟨hu.raw_eq hv he, fun hr hs => (hu.eq_of_continuous hT hr hu.agree).symm.trans
    (he.trans (hv.eq_of_continuous hT hs hv.agree))⟩

variable (a : OrthonormalBasis (Fin d) ℝ E) (hd : 0 < d) (hT : 0 < T) (hτ : 0 ≤ τ)
  (hF : BoundedDivergence F f a) (hb : MemLp F ∞ (torusVolume d))
  (hk : EssentialKernel K D A L)
include hd hT hτ hF hb hk

/-- The second solution determines the constants. The first is the
entropic limit of the common particle family. -/
theorem theorem2_stability (hσ : 0 ≤ σ)
    (hJ : 0 ≤ J) (hM : 0 ≤ M) (hJ' : 0 ≤ J') (hM' : 0 ≤ M')
    (hr : W1Reference r T 0 B C) (heq : FunctionFluxEquation K F r a τ T)
    (hrl : ∀ᵐ t ∂volume.restrict (Icc 0 T), W1Slice (fun x => Real.log (r t x)) J J)
    (hrh : ∀ᵐ t ∂volume.restrict (Icc 0 T), LogHessianSlice (r t) M)
    (hs : W1Reference s T 0 B' C') (hse : FunctionFluxEquation K F s a σ T)
    (hsl : ∀ᵐ t ∂volume.restrict (Icc 0 T), W1Slice (fun x => Real.log (s t x)) J' J')
    (hsh : ∀ᵐ t ∂volume.restrict (Icc 0 T), LogHessianSlice (s t) M') :
    ∃ u v, ReferenceVersion r u T (Real.exp (-J)) ∧ ReferenceVersion s v T (Real.exp (-J')) ∧
      Stability u v (theorem2Constant d B' J' M' (divergenceSize f) σ T)
        (hessianCoefficient d (Real.exp (-J')) B' (B' * J') M')
        (d * (d * (B' * J') / Real.exp (-J'))) (A + L) σ τ T := by
  obtain ⟨u,hu⟩ := theorem2_closed a hd hT hτ hJ hM hF hk hr heq hrl hrh
  obtain ⟨v,hv⟩ := theorem2_closed a hd hT hσ hJ' hM' hF hk hs hse hsl hsh
  exact ⟨u,v,hu.reference,hv.reference,hu.stability a hv hd hT hτ hF hb hk⟩

theorem theorem2_uniqueness
    (hJ : 0 ≤ J) (hM : 0 ≤ M) (hJ' : 0 ≤ J') (hM' : 0 ≤ M')
    (hr : W1Reference r T 0 B C) (heq : FunctionFluxEquation K F r a τ T)
    (hrl : ∀ᵐ t ∂volume.restrict (Icc 0 T), W1Slice (fun x => Real.log (r t x)) J J)
    (hrh : ∀ᵐ t ∂volume.restrict (Icc 0 T), LogHessianSlice (r t) M)
    (hs : W1Reference s T 0 B' C') (hse : FunctionFluxEquation K F s a τ T)
    (hsl : ∀ᵐ t ∂volume.restrict (Icc 0 T), W1Slice (fun x => Real.log (s t x)) J' J')
    (hsh : ∀ᵐ t ∂volume.restrict (Icc 0 T), LogHessianSlice (s t) M')
    (h0 : r 0 =ᵐ[torusVolume d] s 0) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), r t =ᵐ[volume] s t := by
  obtain ⟨u,v,hu,hv,h⟩ := theorem2_stability a hd hT hτ hF hb hk hτ hJ hM hJ' hM'
    hr heq hrl hrh hs hse hsl hsh
  exact (h.uniqueness hu hv hT h0).1

theorem theorem2_bounded_stability (hσ : 0 ≤ σ) (hc : 0 < c) (hb' : 0 < b)
    (hK : ∀ j, ∀ᵐ x ∂torusVolume d, |K j x| ≤ A)
    (hr : W1Reference r T c B C) (heq : FunctionFluxEquation K F r a τ T)
    (hs : W1Reference s T b B' C') (hse : FunctionFluxEquation K F s a σ T) :
    ∃ u v, ReferenceVersion r u T c ∧ ReferenceVersion s v T b ∧
      Stability u v (firstOrderConstant d b B' (d * C') (d * (d * C' / b)) (divergenceSize f) σ T)
        (coefficient d (d * (d * C' / b))) (d * (d * C' / b)) (A + L) σ τ T := by
  obtain ⟨u,hu⟩ := theorem2_bounded_closed a hd hT hτ hc hF hk hK hr heq
  obtain ⟨v,hv⟩ := theorem2_bounded_closed a hd hT hσ hb' hF hk hK hs hse
  exact ⟨u,v,hu.reference,hv.reference,hu.stability a hv hd hT hτ hF hb hk⟩

end JabinWang
