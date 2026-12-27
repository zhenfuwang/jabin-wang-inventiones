import Checks.RepulsionLinearScale

/-!
# Matching upper and lower bounds for the full relative entropy of each marginal
-/

namespace JabinWang
namespace Checks.Repulsion

open MeasureTheory Set Finset Real RepulsivePotential
open scoped ENNReal RealInnerProductSpace ContDiff

variable {N d : ℕ} {σ T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E}

variable {p : (Fin N → Cell d) → ℝ} {k : ℕ} {j : Fin d} {e : Fin d → E}

variable (he : Orthonormal ℝ e) (hσ : 0 < σ)
    (hp : Proposition1Solution (fun _ => 1) ρ w e 0 0 (interaction j) σ σ T)

variable (hT : 0 < T)

include he hσ hp

/-- This lower bound is independent of the length of the interval. -/
theorem marginal_entropy_lower (hN : 1 < N) (hs : s ∈ Icc 0 T) (hk : 0 < k)
    (b : Fin k ↪ Fin N) :
    ENNReal.ofReal (lowerRate σ * (scale N k s)^2) ≤
      absoluteKL (base k d) (marginalDensity (torusVolume d) b (ρ s)) := by
  rcases (show 1 ≤ k from hk).eq_or_lt with ha|ha
  · subst k
    simp [scale]
  let m := marginalDensity (torusVolume d) b (ρ s)
  by_cases hinf : absoluteKL (base k d) m = ⊤
  · exact le_top.trans_eq hinf.symm
  have hm := marginalDensity_mass b (hp.mass s hs)
  have hpos := marginalDensity_nonneg (μ := torusVolume d) b (ae_of_all _ (hp.nonneg s))
  have hk' := absoluteKL_formula hpos hm
  have hf : FiniteEntropyDensity (base k d) m := ⟨hpos,hm,hk'.1.mp hinf⟩
  obtain ⟨_,h⟩ := mode ha j
  obtain ⟨hg,hl⟩ := signal_lower he hσ hp hN hs hk b
  have he := hl.trans (h.square_le hf hg)
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_toReal hinf).le
  rw [hk'.2,scale]
  unfold logPairing at he
  linarith only [he]

include hT

theorem marginal_entropy (hN : 1 < N) (hs : s ∈ Icc 0 T) (hk : 0 < k)
    (b : Fin k ↪ Fin N) :
    let m := marginalDensity (torusVolume d) b (ρ s)
    let H := absoluteKL (base k d) m
    let D := ∫ x, (m x - 1)^2 ∂base k d
    ENNReal.ofReal (lowerRate σ * (scale N k s)^2) ≤ H ∧
      H ≤ ENNReal.ofReal D ∧ D ≤ (linearUpper T * scale N k s)^2 := by
  obtain ⟨hi,hh⟩ := marginal_square_upper he hσ hp hT hN hs hk b
  exact ⟨marginal_entropy_lower he hσ hp hN hs hk b,
    absoluteKL_le_square (marginalDensity_nonneg b (ae_of_all _ (hp.nonneg s)))
      (marginalDensity_mass b (hp.mass s hs)) hi,hh⟩

end Checks.Repulsion

end JabinWang
