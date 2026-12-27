import JabinWang.ComparisonMass
import JabinWang.TimeAverageMoment

/-!
# Essential gradient bounds through the two smoothing steps
-/

namespace JabinWang

open MeasureTheory Set Filter InteractionFields
open scoped ENNReal Topology RealInnerProductSpace

namespace RoughReference

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {u w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {P Q : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s σ τ θ β K G B c M : ℝ}

open Inviscid

variable {p a b : ℝ × Cell d → ℝ} {g : ℝ → Fin d → Cell d → ℝ}
  {R₀ C L J : ℝ} {vₙ : ℕ → ℝ × Cell d → ℝ}
  {gₙ : ℕ → ℝ → Fin d → Cell d → ℝ}

open scoped Convolution

/-- Component bounds on the periodic space-time cover. -/
def Envelope (g : ℝ → Fin d → Cell d → ℝ) (G : ℝ) : Prop :=
  ∀ j, ∀ᵐ z ∂cellTimeVolume d, ‖g z.1 j z.2‖ ≤ G

theorem Envelope.average (h : Envelope g G) {δ : ℝ} (hδ : 0 < δ) :
    Envelope (averageGradient δ g) G :=
  fun j => timeAverage_mono_bound (f := fun z => g z.1 j z.2) (b := fun _ => G) (h j) hδ

theorem smooth_bound (hG : 0 ≤ G) (hf : ∀ᵐ z ∂cellTimeVolume d, ‖a z‖ ≤ G)
    (n : ℕ) (x : ℝ × Cell d) : ‖smoothSeq (cellTimeVolume d) a n x‖ ≤ G := by
  letI : Measure.IsNegInvariant (cellTimeVolume d) :=
    Measure.IsAddHaarMeasure.isNegInvariant_of_regular _
  let u := fun y => if ‖a y‖ ≤ G then a y else 0
  have hu (y) : ‖u y‖ ≤ G := by
    unfold u
    split
    · assumption
    · simpa using hG
  have he : smoothSeq (cellTimeVolume d) a n x = smoothSeq (cellTimeVolume d) u n x := by
    rw [smoothSeq, smoothSeq, mollify, mollify, convolution_eq_swap, convolution_eq_swap]
    refine integral_congr_ae ?_
    filter_upwards [hf] with y hy
    simp only [u, if_pos hy]
  rw [he]
  exact smoothSeq_bound hu n x

theorem Envelope.profile (h : Envelope g G) (hG : 0 ≤ G)
    (hp : RegularDensity p g c B C) (hc : 0 < c)
    (hv : LipschitzTest p a g C) (hm : ∀ u, (∫ x, p (u,x) ∂torusVolume d) = 1) (n) :
    Profile (Function.curry (mollifiedTest p n)) c G := by
  refine ⟨hv.smooth n, hc, fun u x => lower_mollified hp n (u,x), mass_mollified hp hm n, hG, ?_⟩
  intro u j x
  have h₁ := congrFun ((hv.smooth n).partial u j) x
  have h₂ := hv.grad_eq n j (u,x)
  exact (congrArg abs (h₁.symm.trans h₂)).trans_le (smooth_bound hG (h j) n (u,x))

end RoughReference

end JabinWang
