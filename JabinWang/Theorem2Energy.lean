import JabinWang.EnergyEntropy
import JabinWang.EnergySpace
import JabinWang.EssentialKernel

/-!
# Direct first order comparison for the reference class of Theorem 2
-/

namespace JabinWang

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {d N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {T t σ τ c b : ℝ} {r u s v : ℝ → Cell d → ℝ} {κ : KernelDistribution d}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {P Q : Set ℝ}
  {ρ q : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ} {ν : ℕ → ℝ}

open Inviscid FlowEnergy

variable {K : Fin d → Cell d → ℝ} {D : Cell d → ℝ}
  {A L B C B' C' : ℝ} {w : ℕ → ℝ → Cell d → ℝ}

variable (a : OrthonormalBasis (Fin d) ℝ E) (hT : 0 < T) (hF : BoundedDivergence F f a)
include hT hF

/-- Uniqueness does not require a lower bound away from zero, a bound
on the external field, or the pointwise size condition on the kernel. -/
theorem integrable_kernel_uniqueness (hτ : 0 ≤ τ) (hk : IntegrableKernel K D)
    (hr : W1Reference r T c B C) (he : FunctionFluxEquation K F r a τ T)
    (hs : W1Reference s T b B' C') (he' : FunctionFluxEquation K F s a τ T)
    (h₀ : r 0 =ᵐ[torusVolume d] s 0) :
    (∀ᵐ t ∂volume.restrict (Icc 0 T), r t =ᵐ[volume] s t) ∧
    (ContinuousOn (Function.uncurry r) (Icc 0 T ×ˢ univ) →
      ContinuousOn (Function.uncurry s) (Icc 0 T ×ˢ univ) → EqOn r s (Icc 0 T)) := by
  obtain ⟨_,_,hc,_⟩ := FlowEnergy.compare a hT hF hk hr he hs he'
  exact hc.uniqueness hT hτ h₀

/-- Uniqueness for the kernels of Theorem 2, also at zero viscosity. -/
theorem theorem2_weak_uniqueness (hd : 0 < d) (hτ : 0 ≤ τ) (hk : EssentialKernel K D A L)
    (hr : W1Reference r T c B C) (he : FunctionFluxEquation K F r a τ T)
    (hs : W1Reference s T b B' C') (he' : FunctionFluxEquation K F s a τ T)
    (h₀ : r 0 =ᵐ[torusVolume d] s 0) :
    (∀ᵐ t ∂volume.restrict (Icc 0 T), r t =ᵐ[volume] s t) ∧
    (ContinuousOn (Function.uncurry r) (Icc 0 T ×ˢ univ) →
      ContinuousOn (Function.uncurry s) (Icc 0 T ×ˢ univ) → EqOn r s (Icc 0 T)) :=
  integrable_kernel_uniqueness a hT hF hτ (hk.integrable hd) hr he hs he' h₀

/-- The viscosity mismatch is controlled even when one or both
viscosities vanish. The estimate holds at almost every original time. -/
theorem theorem2_energy (hd : 0 < d) (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hk : EssentialKernel K D A L)
    (hr : W1Reference r T c B C) (he : FunctionFluxEquation K F r a τ T)
    (hs : W1Reference s T b B' C') (he' : FunctionFluxEquation K F s a σ T) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), squareGap (torusVolume d) (r t) (s t) ≤
      FlowEnergy.upper d (growth f K D B B' (d*C')) (rootCost τ σ (d*C) (d*C')) t
        (squareGap (torusVolume d) (r 0) (s 0)) := by
  obtain ⟨_,_,hc,_⟩ := FlowEnergy.compare a hT hF (hk.integrable hd) hr he hs he'
  exact hc.raw (DiffusionCost.root hτ hσ _ _)

/-- With a positive density floor the comparison controls relative
entropy as well. The choice of diffusion bound is left open. -/
theorem theorem2_energy_entropy {ε : ℝ} (hd : 0 < d) (hc : 0 < c) (hb : 0 < b)
    (hk : EssentialKernel K D A L)
    (hr : W1Reference r T c B C) (he : FunctionFluxEquation K F r a τ T)
    (hs : W1Reference s T b B' C') (he' : FunctionFluxEquation K F s a σ T)
    (hε : DiffusionCost τ σ (d*C) (d*C') ε) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), densityKL (torusVolume d) (r t) (s t) ≤
      ENNReal.ofReal (FlowEnergy.upper d (growth f K D B B' (d*C')) ε t (2 * max B B' *
        (densityKL (torusVolume d) (r 0) (s 0)).toReal) / (2 * min c b)) := by
  obtain ⟨_,_,h,_⟩ := FlowEnergy.compare a hT hF (hk.integrable hd) hr he hs he'
  exact h.raw_entropy hc hb hε

/-- Under uniform first order bounds, convergence in the initial L²
distance propagates to uniform convergence in space and time on the
closed slab. The representatives are solutions of their equations. -/
theorem integrable_kernel_limit (hk : IntegrableKernel K D)
    (hσ : 0 ≤ σ) (hn : ∀ n, 0 ≤ ν n) (hν : Tendsto ν atTop (𝓝 σ))
    (hw : ∀ n, W1Reference (w n) T c B C)
    (he : ∀ n, FunctionFluxEquation K F (w n) a (ν n) T)
    (hs : W1Reference s T b B' C') (he' : FunctionFluxEquation K F s a σ T)
    (h₀ : Tendsto (fun n => squareGap (torusVolume d) (w n 0) (s 0)) atTop (𝓝 0)) :
    ∃ p q, (∀ n, Comparison (w n) s (p n) q T c b B (d*C) B' (d*C')
        (growth f K D B B' (d*C')) (ν n) σ) ∧
      (∀ n, FunctionFluxEquation K F (Function.curry (p n)) a (ν n) T) ∧
      FunctionFluxEquation K F (Function.curry q) a σ T ∧
      TendstoUniformlyOn (fun n => energy (p n) q) (fun _ => 0) atTop (Icc 0 T) ∧
      TendstoUniformlyOn p q atTop (Icc 0 T ×ˢ univ) := by
  choose p hp using fun n => (hw n).select hT a.orthonormal hF hk (he n)
  obtain ⟨q,hq⟩ := hs.select hT a.orthonormal hF hk he'
  have hC := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (hw 0).gradient_nonneg
  have hC' := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hs.gradient_nonneg
  have hu (n) := (hp n).equation hT.le (he n)
  have hv := hq.equation hT.le he'
  have h (n) : Comparison (w n) s (p n) q T c b B (d*C) B' (d*C')
      (growth f K D B B' (d*C')) (ν n) σ := by
    refine ⟨hp n,hq,hC,hC',?_⟩
    intro ε hε t ht
    rw [← selected_gap (hp n) hq]
    exact estimate a ((hp n).regular hC) (hq.regular hC') hC' hF hk hT (hu n) hv hε ht
  have hg := growth_nonneg f K D (hw 0).density_nonneg hs.density_nonneg hC'
  exact ⟨p,q,h,hu,hv,uniform_energy hg hσ hn h hν h₀,uniform_density hg hσ hn h hν h₀⟩

theorem integrable_kernel_continuous_limit (hk : IntegrableKernel K D)
    (hσ : 0 ≤ σ) (hn : ∀ n, 0 ≤ ν n) (hν : Tendsto ν atTop (𝓝 σ))
    (hw : ∀ n, W1Reference (w n) T c B C)
    (he : ∀ n, FunctionFluxEquation K F (w n) a (ν n) T)
    (hs : W1Reference s T b B' C') (he' : FunctionFluxEquation K F s a σ T)
    (h₀ : Tendsto (fun n => squareGap (torusVolume d) (w n 0) (s 0)) atTop (𝓝 0))
    (hc : ∀ n, ContinuousOn (Function.uncurry (w n)) (Icc 0 T ×ˢ univ))
    (hc' : ContinuousOn (Function.uncurry s) (Icc 0 T ×ˢ univ)) :
    TendstoUniformlyOn (fun n => Function.uncurry (w n)) (Function.uncurry s) atTop
      (Icc 0 T ×ˢ univ) := by
  obtain ⟨p,q,h,_,_,_,hu⟩ := integrable_kernel_limit a hT hF hk hσ hn hν hw he hs he' h₀
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with n hn'
  rintro ⟨t,x⟩ ht
  simp only [Function.uncurry]
  rw [← selected_eq (h n).left hT (hc n) ht.1,← selected_eq (h n).right hT hc' ht.1]
  exact hn' _ ht

end JabinWang
