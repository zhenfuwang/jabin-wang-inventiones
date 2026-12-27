import JabinWang.DelortPair

/-!
# From the score or its slope to the entropy cost in (43)

The score and slope are measured under the one-particle reference
law. No symmetry of the joint density is needed.
-/

namespace JabinWang.Inviscid
open MeasureTheory Finset Real

variable {N d : ℕ} {K : Fin d → Cell d → ℝ} {D : Cell d → ℝ}
  {s : Fin d → Cell d → ℝ} {A B L : ℝ}
  {μ : Measure (Cell d)} [IsProbabilityMeasure μ] {f : (Fin N → Cell d) → ℝ}

def ScoreGrowth (μ : Measure (Cell d)) (s : Fin d → Cell d → ℝ) (B : ℝ) : Prop :=
  LpGrowth μ (fun x => ∑ j, |s j x|) B

def SlopeGrowth (μ : Measure (Cell d)) (s : Fin d → Cell d → ℝ) (B : ℝ) : Prop :=
  ∃ g : Cell d → ℝ, (∀ x, 0 ≤ g x) ∧
    (∀ᵐ x ∂μ, ∀ z j, |s j x - s j z| ≤ g x * ‖torusPoint (x - z)‖) ∧ LpGrowth μ g B

theorem ScoreGrowth.entropy (hs : ScoreGrowth μ s B)
    (hc : ColumnCancellation μ (pairField K D s))
    (hk : ∀ j u, |K j u| ≤ A) (hd : ∀ u, |D u| ≤ L)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hf : FiniteEntropyDensity (Measure.pi fun _ => μ) f) (hN : 0 < N) :
    |pairAverage μ f (rowFluctuation μ (pairField K D s))| ≤
      32 * exp 1 ^ 2 * (A * B + L) *
        (normalizedEntropy N (Measure.pi fun _ => μ) f + 1 / (N : ℝ)) := by
  unfold ScoreGrowth at hs
  exact hc.direct_entropy hf hN (fun _ => by positivity)
    (ae_of_all _ (pairField_bound hk hd s)) ((hs.const_mul hA).add_const hL) (by positivity)

theorem SlopeGrowth.entropy (hs : SlopeGrowth μ s B)
    (hc : ColumnCancellation μ (pairField K D s))
    (hk : OddVelocity K A) (hd : ∀ u, |D u| ≤ L)
    (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hf : FiniteEntropyDensity (Measure.pi fun _ => μ) f) (hN : 0 < N) :
    |pairAverage μ f (rowFluctuation μ (pairField K D s))| ≤
      48 * exp 1 ^ 2 * (d * A * B + L) *
        (normalizedEntropy N (Measure.pi fun _ => μ) f + 1 / (N : ℝ)) := by
  obtain ⟨g, hg, hs, hlp⟩ := hs
  have hA := hk.nonneg
  refine hc.sym_entropy hf hN (fun x => add_nonneg (mul_nonneg (by positivity) (hg x)) hL)
    ?_ ((hlp.const_mul (show 0 ≤ d * A by positivity)).add_const hL) (by positivity)
  filter_upwards [hs] with x hx
  exact hk.sym_bound hd (hg x) hx

end JabinWang.Inviscid
