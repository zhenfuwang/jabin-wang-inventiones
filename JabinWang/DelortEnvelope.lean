import JabinWang.DelortSlice
import JabinWang.AbsolutePairEntropy

/-!
# A common exponential estimate for the two cases of Section 2.7

The coefficient is linear in the velocity and divergence bounds.
The moment parameter B can be different from a uniform bound on
the score. The odd case only uses moments of a one-sided slope.
-/

namespace JabinWang.Inviscid
open MeasureTheory Real Finset FirstOrder

variable {d N : ℕ} {K : Fin d → Cell d → ℝ} {D r : Cell d → ℝ} {s : Fin d → Cell d → ℝ}
  {A B L : ℝ}

/-- The two choices of observables in (44) and (45). -/
structure PairBounds (K : Fin d → Cell d → ℝ) (D r : Cell d → ℝ)
    (s : Fin d → Cell d → ℝ) (A L B : ℝ) : Prop where
  velocity : 0 ≤ A
  divergence : 0 ≤ L
  growth : 0 ≤ B
  bound : ∀ u, |D u| ≤ L
  cases : ((∀ j u, |K j u| ≤ A) ∧ ScoreGrowth (law r) s B) ∨
    (OddVelocity K A ∧ SlopeGrowth (law r) s B)

noncomputable def coefficient (d : ℕ) (B : ℝ) : ℝ :=
  48 * exp 1 ^ 2 * ((d + 1) * B + 1)

theorem coefficient_pos (d : ℕ) (hB : 0 ≤ B) : 0 < coefficient d B := by
  unfold coefficient
  positivity

noncomputable def fluctuation (K : Fin d → Cell d → ℝ) (D r : Cell d → ℝ)
    (s : Fin d → Cell d → ℝ) :=
  rowFluctuation (law r) (pairField K D s)

theorem PairBounds.envelope (h : PairBounds K D r s A L B)
    (hr : ScoreSlice r s) (hk : IntegrableKernel K D) :
    ∃ (φ : Cell d → Cell d → ℝ) (g : Cell d → ℝ) (C : ℝ),
      (∀ n : ℕ, ∀ x : Fin n → Cell d, meanInteraction φ x =
        meanInteraction (fluctuation K D r s) x) ∧
      Measurable (Function.uncurry φ) ∧ DoubleCentered (law r) φ ∧
      (∀ x, 0 ≤ g x) ∧ (∀ᵐ x ∂law r, ∀ y, |φ x y| ≤ g x) ∧ LpGrowth (law r) g C ∧
      0 ≤ C ∧ 16 * exp 1 ^ 2 * C ≤ coefficient d B * (A + L) := by
  haveI := hr.probability
  have hc := hr.cancellation hk
  have hA := h.velocity
  have hL := h.divergence
  have hB := h.growth
  have he : (d : ℝ) * A * B + (A * B + L) ≤ ((d + 1) * B + 1) * (A + L) := by
    linarith only [hA, show 0 ≤ (d : ℝ) * B * L by positivity, mul_nonneg hB hL]
  have hle {C : ℝ} (hh : C ≤ 3 * ((d + 1) * B + 1) * (A + L)) :
      16 * exp 1 ^ 2 * C ≤ coefficient d B * (A + L) := by
    exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 16 * exp 1 ^ 2)).trans_eq
      (by unfold coefficient; ring)
  rcases h.cases with ⟨hv, hs⟩ | ⟨hv, g, hg, hs, hlp⟩
  · let g (x : Cell d) := A * (∑ j, |s j x|) + L
    have hg (x) : 0 ≤ g x := by unfold g; positivity
    have hb (x z) : |pairField K D s x z| ≤ g x := pairField_bound hv h.bound _ _ _
    unfold ScoreGrowth at hs
    refine ⟨_, fun x => 2 * g x, 2 * (A * B + L), fun _ _ => rfl,
      hc.measurable_row, hc.centered, fun x => mul_nonneg zero_le_two (hg x),
      ae_of_all _ fun x z => ?_, ((hs.const_mul hA).add_const hL).const_mul zero_le_two,
      by positivity, hle ?_⟩
    · have ht : |∫ y, pairField K D s x y ∂law r| ≤ g x := by
        rw [← norm_eq_abs]
        simpa using norm_integral_le_of_norm_le_const (μ := law r) (f := pairField K D s x)
          (C := g x) (ae_of_all _ (hb x))
      simp only [fluctuation, rowFluctuation, two_mul]
      exact (abs_sub _ _).trans (add_le_add (hb x z) ht)
    · linarith only [he, hL, mul_nonneg hA hB, show 0 ≤ (d : ℝ) * A * B by positivity]
  · let f (x : Cell d) := d * A * g x + L
    have hb : ∀ᵐ x ∂law r, ∀ z, |symPair (pairField K D s) x z| ≤ f x := by
      filter_upwards [hs] with x hx
      exact hv.sym_bound h.bound (hg x) hx
    have hp := (hlp.const_mul (show 0 ≤ d * A by positivity)).add_const hL
    refine ⟨symPair (fluctuation K D r s), _, _, fun _ x => ?_,
      measurable_symPair hc.measurable_row, hc.sym_centered, ?_, hc.sym_row_bound hb hp,
      (hp.const_mul zero_le_two).add_const (by positivity), by positivity, hle ?_⟩
    · rw [meanInteraction, meanInteraction, pairSum_symPair]
    · intro x
      have := hg x
      unfold f
      positivity
    · linarith only [he, mul_nonneg hA hB]

end JabinWang.Inviscid
