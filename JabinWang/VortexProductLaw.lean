import JabinWang.Theorem2Vorticity
import JabinWang.InviscidRawTraces

/-!
# Constructing diffusive vortex laws for comparison with arbitrary reference viscosity
-/

namespace JabinWang
namespace SquareGreen

open MeasureTheory Set Filter Inviscid
open scoped ENNReal Topology

noncomputable section

variable {N : ℕ} {T t σ τ c B J M Γ A U G : ℝ} {r v : ℝ → Cell 2 → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin 2 → E} {ρ : ℝ → (Fin N → Cell 2) → ℝ}

/-- Product initial data, positive particle viscosity and a common witness
for the two forms of the singular interaction. -/
structure ProductLaw (ρ : ℝ → (Fin N → Cell 2) → ℝ) (e : Fin 2 → E)
    (p : Cell 2 → ℝ) (Γ τ T : ℝ) : Prop where
  positive : 0 < τ
  finite : absoluteKL (Measure.pi fun _ => torusVolume 2) (ρ 0) ≠ ∞
  solution : ∃ w, Proposition1Solution (productDensity N p) ρ w e 0 0
    (functionKernel (biot Γ)) τ τ T ∧ FunctionEntropySolution ρ w e 0 0 (biot Γ) 0 τ T

theorem product_law (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin 2) ℝ E) (Γ : ℝ) (hv : ReferenceVersion r v T c) :
    ∃ ρ : ℝ → (Fin N → Cell 2) → ℝ, ProductLaw ρ e (r 0) Γ τ T := by
  have hR := isCorrection (Γ / (2 * Real.pi))
  have hk : NegSobolev (functionKernel (biot Γ)) := hR.biot_mem _
  have hd := (biot_divergence Γ).div_mem
  obtain ⟨hn,hm,h0⟩ := hv.initial_product hT.le N
  have hf := (hv.finite_iff hT.le hN hn hm).mp (h0.trans_ne ENNReal.zero_ne_top)
  obtain ⟨ρ,w,hw⟩ := proposition1 hN hT hτ le_rfl e hk hd (no_external_field e)
    MemLp.zero hn hm hf
  have hi : absoluteKL (Measure.pi fun _ => torusVolume 2) (ρ 0) ≠ ∞ :=
    (densityKL_congr hw.initial_law (ae_eq_refl _)).trans_ne hf
  exact ⟨ρ, hτ, hi, w, hw, (biotSavart_entropy_iff hT hτ e hR
    (no_external_field e) hi).mpr hw.toCompactEntropySolution⟩

namespace ProductLaw

variable {p : Cell 2 → ℝ}

theorem initial (h : ProductLaw ρ e p Γ τ T) :
    ρ 0 =ᵐ[Measure.pi fun _ => torusVolume 2] productDensity N p :=
  h.solution.choose_spec.1.initial_law

theorem symmetric (h : ProductLaw ρ e p Γ τ T) (ht : t ∈ Icc 0 T) :
    ExchangeableDensity (torusVolume 2) (ρ t) :=
  h.solution.choose_spec.1.symmetric (productDensity_exchangeable _ _ _) t ht

theorem limit (h : ProductLaw ρ e p Γ τ T) : JointLimit ρ ρ T :=
  h.solution.choose_spec.1.limit

theorem initial_kl (h : ProductLaw ρ e (r 0) Γ τ T) (hT : 0 ≤ T)
    (hv : ReferenceVersion r v T c) : particleKL (torusVolume 2) (ρ 0) (r 0) = 0 :=
  (particleKL_congr h.initial (ae_eq_refl _)).trans (hv.initial_product hT N).2.2

/-- Positive particle viscosity permits comparison with every nonnegative
reference viscosity, including zero. The original laws have continuous
traces, so both estimates hold at all times without changing them. -/
theorem comparison (h : ProductLaw ρ e (r 0) Γ τ T) (hN : 0 < N) (hT : 0 < T)
    (hf : ClosedFamily r v e 0 0 (biot Γ) 0 A 0 c M U G σ T)
    (hr : ContinuousOn (Function.uncurry r) (Icc 0 T ×ˢ univ)) :
    ClosedLinear ρ r M A σ τ T ∧ ClosedQuadratic ρ r U A σ τ G T := by
  obtain ⟨w,_,hw⟩ := h.solution
  obtain ⟨_,hl,hq⟩ := hf.continuous hN hT h.positive.le (WeakSolution.of_function hw A)
    h.finite hr (h.limit.jointTraceContinuous hT)
  rw [add_zero] at hl hq
  exact ⟨hl,hq (fun hz => (h.positive.ne' hz).elim)⟩

end ProductLaw

end

end SquareGreen

end JabinWang
