import JabinWang.SkewRepartition
import JabinWang.Proposition1

/-!
# Estimates (9) and (10) for a drift with a skew component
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
  {t s T σ τ c B C R G : ℝ} {p : Config N d → ℝ}
  {g : ℝ → Fin d → Cell d → ℝ} {u : ℕ → ℝ → Fin d → Cell d → ℝ}

variable {A : Potential d} {φ : SpaceTime N d → ℝ} {η : ℝ}
  {K θ ξ β : ℝ}

variable {l : ℝ × Cell d → ℝ}

open RoughReference FirstOrder
variable {M L ξ₀ C₀ R₀ : ℝ}

open SingularFlow

/-- The same law and weak gradient give (8), (9), (10) and all equations
up to the terminal time, with no contribution from the skew matrix to
the production rate or pair estimate. -/
structure Proposition1Solution (A : Potential d) (p : Config N d → ℝ)
    (q : ℝ → Config N d → ℝ) (w : Fin N → SpaceTime N d → E)
    (e : Fin d → E) (F : Cell d → E) (f : Cell d → ℝ) (κ : KernelDistribution d)
    (σ τ T : ℝ) : Prop extends Constructed A p q w e F f κ τ T where
  nine :
    let m := Measure.pi (fun _ : Fin N => torusVolume d)
    ∀ s ∈ Icc 0 T, DissipationAt q w e f κ τ s ∧
      (∫ x, q s x * Real.log (q s x) ∂m) +
        τ / 2 * (∑ i, ∫ z, ‖w i z‖ ^ 2 / q z.1 z.2 ∂(volume.restrict (Ioc 0 s)).prod m) ≤
      (∫ x, p x * Real.log (p x) ∂m) +
        N * s * frobeniusNegativeNorm (kernelDiv κ) ^ 2 / (2 * σ) + N * s * divergenceSize f
  ten : ∀ {φ : ℝ → (Fin 2 → Cell d) → ℝ} {D : Fin d → ℝ → (Fin 2 → Cell d) → ℝ}
    {M : ℝ → ℝ}, PairSobolev φ D M T → ∀ s ∈ Icc 0 T, ParticlePairBounds p q κ f σ s φ

theorem Constructed.proposition1 (hN : 0 < N) (hσ : 0 < σ) (hle : σ ≤ τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h : Constructed A p q w e F f κ τ T) :
    Proposition1Solution A p q w e F f κ σ τ T := by
  have he := e.orthonormal
  have ht := h.selected.prepared.testing
  have hi := h.selected.prepared.initial
  have hx (hs : ExchangeableDensity (torusVolume d) p) : ExchangeableOn q T :=
    (ae_restrict_mem measurableSet_Icc).mono fun s hst => h.symmetric hs s hst
  refine ⟨h,?_,?_⟩
  · intro _ s hs
    have hu := h.finiteAt hi s hs
    exact ⟨hu,ht.nine hσ hle he hk hd hF h.initial_law hs hu⟩
  intro φ D M hφ s hs
  exact ht.ten hN hσ hle he hk hd hF h.initial_law (hs.1.trans hs.2) hx hφ hs
    (h.finiteAt hi s hs)

theorem Proposition1Solution.original (h : Proposition1Solution 0 p q w e F f κ σ τ T) :
    JabinWang.Proposition1Solution p q w e F f κ σ τ T :=
  ⟨zero_closed_iff.mp h.toClosedSolution,h.initial_law,h.symmetric,h.selected.closed,h.limit,
    fun s hs => zero_equationAt_iff.mp (h.equation_at s hs),h.nine,h.ten⟩

theorem Proposition1Solution.regroup (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    {D : Cell d → E} {A' : Potential d}
    (h : Proposition1Solution A p q w e F f κ σ τ T)
    (hu : Represents (A.diff A') D e) (ha : AbsolutePotential (fun x => ‖D x‖)) :
    Proposition1Solution A' p q w e (F + D) f κ σ τ T :=
  ⟨h.toConstructed.regroup hN hT hτ e hk hd hF hu ha,h.nine,h.ten⟩

theorem Proposition1Solution.ordinary (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    {D : Cell d → E}
    (h : Proposition1Solution A p q w e F f κ σ τ T)
    (hu : Represents A D e) (ha : AbsolutePotential (fun x => ‖D x‖)) :
    JabinWang.Proposition1Solution p q w e (F + D) f κ σ τ T := by
  have he : Represents (A.diff 0) D e := A.diff_zero.symm ▸ hu
  exact (h.regroup hN hT hτ e hk hd hF he ha).original

end Skew

end

end JabinWang
