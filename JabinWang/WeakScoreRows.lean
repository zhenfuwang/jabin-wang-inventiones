import JabinWang.ScoreRowsTransfer
import JabinWang.ReferenceScoreObservation
import JabinWang.SectionEstimate
import JabinWang.EssentialLength

/-!
# First-order data for the transposed interaction
-/

namespace JabinWang

open MeasureTheory Filter FirstOrder
open Finset
open scoped RealInnerProductSpace ENNReal Topology

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {u w : Fin N → ℝ × (Fin N → Cell d) → E}
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {i l : Fin N}
  {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ}
  {U L : Fin d → Cell d → ℝ} {K B G c M β s T : ℝ}
  {b ψ r : Cell d → ℝ} {g : Fin d → Cell d → ℝ}
  {D : InteractionFields (Cell d) d} {f : Cell d → ℝ} {A C J : ℝ}
  {μ : Measure (ℝ × (Fin N → Cell d))} [IsProbabilityMeasure μ]

variable {k : Fin (d*d)}

/-- The auxiliary fields store only the potential and the weak gradient.
The two unused slots have been set to zero. -/
noncomputable def reverseFields (W : Fin d → Fin d → Cell d → ℝ) (g : Fin d → Cell d → ℝ) :
    InteractionFields (Cell d) d := ⟨translatedMatrix W,0,g,0⟩

theorem RelativeFlow.State.rows (h : RelativeFlow.State r g c G)
    (hk : KernelSplit κ W U K) (hb : ∀ j x, |g j x| ≤ M) :
    ScoreRows (reverseFields W g) r (M / c) K := by
  have ht (j x) : |RelativeFlow.score r g j x| ≤ M / c :=
    Inviscid.quotient_bound h.positive (h.lower x) (hb j x)
  refine ⟨h.probability,fun j => (h.score_obs j).measurable,ht,
    fun k => (reverse_entry_bound hk h (row k) (col k)).1,?_,h.reverse_mean_zero hk⟩
  intro k x y
  change |RelativeFlow.score r g (row k) y * W (row k) (col k) (y-x)| ≤ _
  rw [abs_mul]
  exact mul_le_mul (ht _ _) (hk.matrix_bound _ _ _) (abs_nonneg _)
    ((abs_nonneg _).trans (ht (row k) y))

/-- Keep the intrinsic component bound when choosing pointwise versions.
Changing the weak gradient on a null set leaves the state unchanged. -/
theorem GradientSize.bounded_representative (hm : GradientSize g M) (hr : TorusW11 r g)
    (hc : 0 < c) (hl : ∀ᵐ x ∂torusVolume d, c ≤ r x) (hp : (∫ x, r x ∂torusVolume d) = 1) :
    ∃ v f G, v =ᵐ[volume] r ∧ (∀ j, f j =ᵐ[volume] g j) ∧
      RelativeFlow.State v f c G ∧ (∀ j x, |f j x| ≤ M) := by
  obtain ⟨v,a,G,hv,ha,h⟩ := hm.representative hr hc hl hp
  let f := fun j x => if |a j x| ≤ M then a j x else 0
  have he (j) : a j =ᵐ[volume] f j := by
    filter_upwards [ha j,periodic_ae_of_cell (p := fun y => |y| ≤ M)
      (hr.periodic_grad j) (hm.entry j)] with x hx hy
    exact (if_pos (hx ▸ hy : |a j x| ≤ M)).symm
  have hper (j : Fin d) (b : Fin d → ℤ) : Function.Periodic (f j) (fun k => (b k : ℝ)) := by
    intro x
    simp only [f,h.periodic_grad j b x]
  have hw := h.toTorusW11.congr_ae (ae_eq_refl _) h.periodic he hper
  refine ⟨v,f,G,hv,fun j => (he j).symm.trans (ha j),
    ⟨⟨hw,h.continuous,h.lower,?_,?_⟩,hc,h.upper,h.mass⟩,?_⟩
  · exact fun j => Measurable.ite (measurableSet_le (h.measurable j).abs measurable_const)
      (h.measurable j) measurable_const
  · intro j x
    unfold f
    split
    · exact h.bound j x
    · simpa using h.nonneg
  · intro j x
    unfold f
    split
    · assumption
    · simpa using hm.nonneg
end JabinWang
