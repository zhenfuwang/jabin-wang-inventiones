import JabinWang.SkewExistence
import JabinWang.SkewResult
import JabinWang.Proposition1FormBound

/-!
# One law for all tests on the closed interval
-/

namespace JabinWang

open MeasureTheory Filter Inviscid
open Set (Icc Ioc Ico Ioo)
open Finset
open Existence (Config SpaceTime base region dx dx_moving moving_top)
open scoped RealInnerProductSpace ENNReal Topology

noncomputable section

namespace Skew

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q ρ : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s T σ τ c B C R G h : ℝ} {p : Config N d → ℝ}
  {g : ℝ → Fin d → Cell d → ℝ} {u : ℕ → ℝ → Fin d → Cell d → ℝ}

variable {A : Potential d} {φ : SpaceTime N d → ℝ} {η : ℝ}
  {K θ ξ β : ℝ}

variable {l : ℝ × Cell d → ℝ}

open RoughReference FirstOrder
variable {M L ξ₀ C₀ R₀ : ℝ}

open SingularFlow

theorem Selected.self (h : Selected A ρ q w e F f κ τ T) :
    Selected A q q w e F f κ τ T :=
  ⟨⟨h.version.measurable',h.version.measurable',ae_eq_refl _,ae_of_all _ fun _ => ae_eq_refl _⟩,
    h.prepared,h.closed⟩

/-- A single solution realizes the prescribed initial distribution and
satisfies both the prefix equation and entropy inequality at every time. -/
structure Constructed (A : Potential d) (p : Config N d → ℝ) (q : ℝ → Config N d → ℝ)
    (w : Fin N → SpaceTime N d → E) (e : Fin d → E) (F : Cell d → E)
    (f : Cell d → ℝ) (κ : KernelDistribution d) (τ T : ℝ) : Prop
    extends ClosedSolution A q w e F f κ τ T where
  selected : Selected A q q w e F f κ τ T
  initial_law : q 0 =ᵐ[base N d] p
  symmetric : ExchangeableDensity (torusVolume d) p →
    ∀ s ∈ Icc 0 T, ExchangeableDensity (torusVolume d) (q s)
  strong : StrongTraceAt q q T 0 p
  current : ParticleCurrent q F T
  limit : JointLimit q q T
  equation_at : ∀ s ∈ Icc 0 T, EquationAt A q w e F κ τ s

theorem Selected.constructed (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h : Selected A ρ q w e F f κ τ T) (hi : ρ 0 =ᵐ[base N d] p)
    (hx : ExchangeableDensity (torusVolume d) p → ExchangeableOn ρ T)
    (hu : ParticleCurrent q F T) : Constructed A p q w e F f κ τ T := by
  have hs := h.self
  obtain ⟨hl,he⟩ := hs.closed_of_current hT e (kernelSplit_chosen hk hd) hF.measurable hu
  obtain ⟨_,ht⟩ := h.traces
  have hp := h.version.initial.symm.trans hi
  exact ⟨h.toClosedSolution hτ e.orthonormal (kernelSplit_chosen hk hd) hF,hs,hp,
    fun he _ hst => ht.exchangeable (hx he) hst,
    (hs.strong_initial hN hT hτ e hk hd hF).congr hp,hu,hl,he⟩

/-- The multiplier is required only of the ordinary part of the drift. -/
theorem exists_constructed (A : Potential d) (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hb : FieldMultiplier F e)
    (hn : ∀ᵐ x ∂base N d, 0 ≤ p x) (hm : (∫ x, p x ∂base N d) = 1)
    (h₀ : absoluteKL (base N d) p ≠ ⊤) :
    ∃ q w, Constructed A p q w e F f κ τ T := by
  obtain ⟨P,he⟩ := Existence.Initial.of_ae hn hm h₀
  obtain ⟨ρ,w,hp,hρ,hx⟩ := exists_solution_of_multiplier A hT.le hτ e.orthonormal hk hd hF hb P
  have hi : ρ 0 =ᵐ[base N d] p := hp.symm ▸ he.symm
  obtain ⟨q,hq⟩ := hρ.selection hN hT hτ e hk hd hF
    ((densityKL_congr hi (ae_eq_refl _)).trans_ne h₀)
  have hu := hq.prepared.testing.current_of_absolute e hT.le hq.prepared.fisher hF
    ((fieldMultiplier_iff e hF).mp hb)
  exact ⟨q,w,hq.constructed hN hT hτ e hk hd hF hi (fun h => hx (h.congr he)) hu⟩

end Skew

end

end JabinWang
