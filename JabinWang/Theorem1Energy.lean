import JabinWang.SingularSobolev
import JabinWang.SingularLimit

/-!
# First order stability and uniqueness for the singular reference equation in Theorem 1
-/

namespace JabinWang

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {d N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {T t σ τ c b : ℝ} {r u s v : ℝ → Cell d → ℝ} {κ : KernelDistribution d}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {P Q : Set ℝ}
  {ρ q : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ} {ν : ℕ → ℝ}

open Inviscid

variable {B C B' C' : ℝ} {w : ℕ → ℝ → Cell d → ℝ}

variable (hT : 0 < T) (hτ : 0 < τ)
  (a : OrthonormalBasis (Fin d) ℝ E)
  (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f a)

include hT hk hd hF

/-- The gradient in the integrated error is the canonical weak gradient
of the original density. No positive density floor is required. -/
theorem theorem1_energy {α : ℝ} (hα : 0 < α) (hατ : α ≤ τ)
    (hr : W1Reference r T c B C) (he : CompactFluxEquation κ F r a τ T)
    (hs : W1Reference s T b B' C') (he' : CompactFluxEquation κ F s a σ T) :
    IntervalIntegrable (fun t => FlowEnergy.gradientGap (canonicalGrad r t) (canonicalGrad s t))
      volume 0 T ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T), squareGap (torusVolume d) (r t) (s t) +
        2*(τ-α)*FlowEnergy.integratedGap (canonicalGrad r) (canonicalGrad s) t ≤
      FlowEnergy.upper d (SingularFlow.growth κ f α (d*C) B' (d*C'))
        (SingularFlow.penalty α τ σ (d*C')) t (squareGap (torusVolume d) (r 0) (s 0)) := by
  obtain ⟨_,_,h,_⟩ := SingularFlow.compare a hT hF hk hd hr he hs he'
  exact ⟨h.integrable, h.raw hα hατ⟩

include hτ

/-- Uniqueness in the weak first order reference class. The same
external field can be unbounded and the interaction need not be a function. -/
theorem theorem1_weak_uniqueness
    (hr : W1Reference r T c B C) (he : CompactFluxEquation κ F r a τ T)
    (hs : W1Reference s T b B' C') (he' : CompactFluxEquation κ F s a τ T)
    (h₀ : r 0 =ᵐ[torusVolume d] s 0) :
    (∀ᵐ t ∂volume.restrict (Icc 0 T), r t =ᵐ[volume] s t) ∧
    (ContinuousOn (Function.uncurry r) (Icc 0 T ×ˢ univ) →
      ContinuousOn (Function.uncurry s) (Icc 0 T ×ˢ univ) → EqOn r s (Icc 0 T)) := by
  obtain ⟨_,_,h,_⟩ := SingularFlow.compare a hT hF hk hd hr he hs he'
  exact h.uniqueness hT hτ h₀

/-- A single admissible Sobolev exponent implies the required first
order bounds. This also works when the common lower bound is zero. -/
theorem theorem1_sobolev_uniqueness
    (hr : TorusReference r T c P) (hp : referenceExponent d ∈ P)
    (he : CompactFluxEquation κ F r a τ T)
    (hs : TorusReference s T b Q) (hq : referenceExponent d ∈ Q)
    (he' : CompactFluxEquation κ F s a τ T) (h₀ : r 0 =ᵐ[torusVolume d] s 0) :
    (∀ᵐ t ∂volume.restrict (Icc 0 T), r t =ᵐ[volume] s t) ∧
    (ContinuousOn (Function.uncurry r) (Icc 0 T ×ˢ univ) →
      ContinuousOn (Function.uncurry s) (Icc 0 T ×ˢ univ) → EqOn r s (Icc 0 T)) := by
  obtain ⟨_,hu⟩ := SingularFlow.of_exponent hr hp
  obtain ⟨_,hv⟩ := SingularFlow.of_exponent hs hq
  exact theorem1_weak_uniqueness hT hτ a hk hd hF hu he hv he' h₀

/-- For a fixed positive limiting diffusivity, convergence of the initial
data in L² yields uniform convergence of the continuous representatives
and strong space-time L² convergence of the weak gradients. -/
theorem theorem1_weak_limit (hν : Tendsto ν atTop (𝓝 τ))
    (hr : W1Reference r T c B C) (he : CompactFluxEquation κ F r a τ T)
    (hw : ∀ n, W1Reference (w n) T b B' C')
    (he' : ∀ n, CompactFluxEquation κ F (w n) a (ν n) T)
    (h₀ : Tendsto (fun n => squareGap (torusVolume d) (r 0) (w n 0)) atTop (𝓝 0)) :
    ∃ p u, (∀ n, SingularFlow.Comparison r (w n) p (u n) κ f T c b B (d*C) B' (d*C') τ (ν n)) ∧
      CompactFluxEquation κ F (Function.curry p) a τ T ∧
      (∀ n, CompactFluxEquation κ F (Function.curry (u n)) a (ν n) T) ∧
      TendstoUniformlyOn u p atTop (Icc 0 T ×ˢ univ) ∧
      TendstoUniformlyOn (fun n => FlowEnergy.integratedGap (canonicalGrad r)
        (canonicalGrad (w n))) (fun _ => 0) atTop (Icc 0 T) := by
  obtain ⟨p,hp,hp'⟩ := SingularFlow.select hr hT a.orthonormal hF hk he
  choose u hu hu' using fun n => SingularFlow.select (hw n) hT a.orthonormal hF hk (he' n)
  have hC := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hr.gradient_nonneg
  have hC' := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (hw 0).gradient_nonneg
  have h (n) := SingularFlow.of_selected a hT hF hk hd hp hC hp' (hu n) hC' (hu' n)
  exact ⟨p,u,h,hp',hu',SingularFlow.uniform_density hτ h hν h₀,
    SingularFlow.uniform_gradient hτ h hν h₀⟩

theorem theorem1_weak_continuous_limit (hν : Tendsto ν atTop (𝓝 τ))
    (hr : W1Reference r T c B C) (he : CompactFluxEquation κ F r a τ T)
    (hw : ∀ n, W1Reference (w n) T b B' C')
    (he' : ∀ n, CompactFluxEquation κ F (w n) a (ν n) T)
    (h₀ : Tendsto (fun n => squareGap (torusVolume d) (r 0) (w n 0)) atTop (𝓝 0))
    (hc : ContinuousOn (Function.uncurry r) (Icc 0 T ×ˢ univ))
    (hc' : ∀ n, ContinuousOn (Function.uncurry (w n)) (Icc 0 T ×ˢ univ)) :
    TendstoUniformlyOn (fun n => Function.uncurry (w n)) (Function.uncurry r) atTop
      (Icc 0 T ×ˢ univ) ∧
    TendstoUniformlyOn (fun n => FlowEnergy.integratedGap (canonicalGrad r)
      (canonicalGrad (w n))) (fun _ => 0) atTop (Icc 0 T) := by
  obtain ⟨p,u,h,_,_,hu,hg⟩ := theorem1_weak_limit hT hτ a hk hd hF hν hr he hw he' h₀
  refine ⟨Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_,hg⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with n hn
  rintro ⟨t,x⟩ ht
  simp only [Function.uncurry]
  rw [← FlowEnergy.selected_eq (h n).left hT hc ht.1,
    ← FlowEnergy.selected_eq (h n).right hT (hc' n) ht.1]
  exact hn _ ht

end JabinWang
