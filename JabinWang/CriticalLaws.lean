import JabinWang.Theorem1FormBound
import JabinWang.InitialRelative

/-!
# A single choice of initial laws and gradients for all reference equations
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {N d : ℕ} {T σ σN c θ : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d} {r v : ℝ → Cell d → ℝ}
  {τ : ℕ → ℝ} {p : ∀ N : ℕ, (Fin N → Cell d) → ℝ}
  {e : Fin d → E} {ρ : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ}

  {w : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell d) → E} {P : Set ℝ}

/-- The labels and all spatial observations share the same explicit
coefficient at each particle number. The family is chosen before any
reference equation or any marginal order. -/
structure CriticalLaws (p : ∀ N : ℕ, (Fin N → Cell d) → ℝ)
    (ρ : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ)
    (w : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell d) → E)
    (e : Fin d → E) (F : Cell d → E) (f : Cell d → ℝ) (κ : KernelDistribution d)
    (T : ℝ) (τ : ℕ → ℝ) : Prop extends InitialLaws p ρ w e F f κ T τ where
  current : ∀ N, 0 < N → ParticleCurrent (ρ N) F T
  moments : ∀ N, 0 < N → ShiftedControl (p N) (ρ N) T (currentCoefficient N κ f (τ N) T)

theorem proposition1_family_of_form_bound (hT : 0 < T) (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e)
    (hb : FormMultiplier (fun x => ‖F x‖))
    (hτ : ∀ N, 0 < N → 0 < τ N)
    (hn : ∀ N, 0 < N → ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ p N x)
    (hm : ∀ N, 0 < N → (∫ x, p N x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (h₀ : ∀ N, 0 < N → absoluteKL (Measure.pi fun _ => torusVolume d) (p N) ≠ ∞) :
    ∃ ρ w, CriticalLaws p ρ w e F f κ T τ := by
  have hex (N) (hN : 0 < N) := proposition1_of_form_bound hN hT (hτ N hN)
    le_rfl e hk hd hF hb (hn N hN) (hm N hN) (h₀ N hN)
  choose! ρ w hw using hex
  exact ⟨ρ,w,⟨hT,hτ,fun N hN => (hw N hN).1,h₀⟩,fun N hN => (hw N hN).2.1,
    fun N hN => (hw N hN).2.2⟩

theorem CriticalLaws.theorem1 (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h : CriticalLaws p ρ w e F f κ T τ) (N : ℕ) (hN : 0 < N) :
    Theorem1Solution (p N) (ρ N) (w N) e F f κ (τ N) (τ N) T :=
  (h.particle N hN).theorem1 hN h.time (h.positive N hN) le_rfl e hk hd hF (h.current N hN)

theorem InitialLaws.compare (hσ : 0 < σ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h : InitialLaws p ρ w e F f κ T τ)
    (hr : TorusReference r T c P) (hp : referenceExponent d ∈ P)
    (heq : CompactFluxEquation κ F r e σ T) :
    ∃ v, InitialFamily p ρ r v e F f κ T σ c τ (fun a => TorusReference a T c P) := by
  obtain ⟨v,hv⟩ := theorem1_quadratic_uniform h.time hc e hk hd hF hr hp heq
  refine ⟨v,⟨hv.toReferenceVersion,h.time,hσ,hv.regularity,hv.equation,?_⟩,
    fun N hi => ⟨w N,h.particle N hi⟩,h.finite⟩
  exact fun N hi => (h.particle N hi).selected hi h.time (h.positive N hi) hσ hc e hk hd
    hF hr hp heq hv

end JabinWang
