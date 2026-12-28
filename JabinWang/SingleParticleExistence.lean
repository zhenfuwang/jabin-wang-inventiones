import JabinWang.SingleParticleDissipation
import JabinWang.Noninteracting

/-!
# Existence of a scalar entropy solution from Proposition 1
-/

namespace JabinWang

open MeasureTheory Set Filter Inviscid
open scoped ENNReal Topology RealInnerProductSpace

namespace SingleParticle

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {κ : KernelDistribution d} {F : Cell d → E} {f g : Cell d → ℝ}
  {ρ : ℝ → (Fin 1 → Cell d) → ℝ} {φ : ℝ × Cell d → ℝ}
  {σ T s : ℝ} {w : Fin 1 → ℝ × (Fin 1 → Cell d) → E}

/-- A scalar solution of (2) at K = 0, with the full Fisher coefficient
and the initial trace. There is no smoothness assumption on the solution. -/
structure ScalarEntropySolution (g : Cell d → ℝ) (r : ℝ → Cell d → ℝ) (G : ℝ × Cell d → E)
    (e : Fin d → E) (F : Cell d → E) (f : Cell d → ℝ) (σ T : ℝ) : Prop
    extends ScalarSolution g r e F σ T where
  trace : ∀ s ∈ Icc 0 T, ∀ ψ : Cell d → ℝ, Measurable ψ → (∃ C, ∀ x, |ψ x| ≤ C) →
    Tendsto (fun u => ∫ x, r u x * ψ x ∂torusVolume d)
      (traceFilter T s) (𝓝 (∫ x, r s x * ψ x ∂torusVolume d))
  weak : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ j, TorusPartial (r s) (fun x => ⟪G (s,x),e j⟫) j
  entropy : ∀ s ∈ Icc 0 T, Integrable (fun x => r s x * Real.log (r s x)) (torusVolume d)
  fisher : ∀ s ∈ Icc 0 T, ScalarFisher r G s
  force : ∀ s ∈ Icc 0 T, Integrable (fun z => r z.1 z.2 * f z.2) (slab d s)
  inequality : ∀ s ∈ Icc 0 T,
    (∫ x, r s x * Real.log (r s x) ∂torusVolume d) +
        σ * (∫ z, ‖G z‖ ^ 2 / r z.1 z.2 ∂slab d s) ≤
      (∫ x, r 0 x * Real.log (r 0 x) ∂torusVolume d) -
        ∫ z, r z.1 z.2 * f z.2 ∂slab d s

theorem of_proposition1 {θ : ℝ} (e : OrthonormalBasis (Fin d) ℝ E)
    (hT : 0 ≤ T) (hF : BoundedDivergence F f e)
    (h : Proposition1Solution (fun x => g (x 0)) ρ w e F f κ θ σ T) :
    ScalarEntropySolution g (density ρ) (gradient w) e F f σ T := by
  have htr (s) (hs : s ∈ Icc 0 T) (ψ : Cell d → ℝ) (hm : Measurable ψ)
      (hb : ∃ C, ∀ x, |ψ x| ≤ C) := h.limit.limit s hs (fun x => ψ (x 0))
    (hm.comp (measurable_pi_apply 0)) (let ⟨C,hC⟩ := hb; ⟨C,fun x => hC (x 0)⟩)
  simp only [integral, embed] at htr
  refine ⟨of_solution e hT hF.measurable h,htr,weak_slices e.orthonormal h,
    fun s hs => entropy (h.nine s hs).1,fun s hs => scalar_fisher (h.nine s hs).1.fisher,
    fun s hs => ?_,fun s hs => dissipation h.measurable h.nonneg (h.nine s hs).1.dissipation⟩
  exact force_integrable h.measurable h.nonneg
    (fun _ hu => h.mass _ (Icc_subset_Icc_right hs.2 hu)) hF

/-- Proposition 1 gives scalar existence for the same multiplier class
when the one-particle initial law has finite entropy. -/
theorem existence (e : OrthonormalBasis (Fin d) ℝ E)
    (hT : 0 < T) (hσ : 0 < σ) (hF : BoundedDivergence F f e) (hb : FieldMultiplier F e)
    (hn : ∀ᵐ x ∂torusVolume d, 0 ≤ g x) (hm : (∫ x, g x ∂torusVolume d) = 1)
    (hi : absoluteKL (torusVolume d) g ≠ ∞) :
    ∃ r G, ScalarEntropySolution g r G e F f σ T := by
  let u := fun x : Fin 1 → Cell d => g (x 0)
  have hn' : ∀ᵐ x ∂jointVolume 1 d, 0 ≤ u x := (preserving d).quasiMeasurePreserving.ae hn
  have hm' : (∫ x, u x ∂jointVolume 1 d) = 1 := ((preserving d).integral_comp' g).trans hm
  have hi' : absoluteKL (jointVolume 1 d) u ≠ ∞ := by
    have hu := (preserving d).integrable_comp_of_integrable
      (g := fun x => g x * Real.log (g x)) ((absoluteKL_formula hn hm).1.mp hi)
    apply (absoluteKL_formula hn' hm').1.mpr
    simpa only [Function.comp_def, u] using hu
  obtain ⟨ρ,w,h⟩ := proposition1_of_multiplier (N := 1) one_pos hT hσ le_rfl e
    NegSobolev.zero DivergenceFreeKernel.zero.div_mem hF hb hn' hm' hi'
  exact ⟨_,_,of_proposition1 e hT.le hF h⟩

end SingleParticle

end JabinWang
