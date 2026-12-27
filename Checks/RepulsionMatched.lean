import Checks.RepulsionLinear

/-!
# Sharp finite marginal rates with no initial or diffusivity mismatch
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

open Filter
open scoped Topology

variable {m : ℕ → ℕ} {t u : ℕ → ℝ}
  {P : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ}
  {W : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell d) → E}

/-- A single family under the hypotheses of Theorem 1 simultaneously
realizes the linear variation and quadratic relative entropy scales.
All marginal choices, times and particle counts use the same constants. -/
theorem matched_rates (j : Fin d) (hT : 0 < T) (hσ : 0 < σ)
    (e : OrthonormalBasis (Fin d) ℝ E) :
    let r := fun (_ : ℝ) (_ : Cell d) => (1 : ℝ)
    0 < linearLower σ T ∧ 0 < linearUpper T ∧ 0 < lowerRate σ ∧
    ∃ (P : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ)
      (W : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell d) → E),
      ∀ N, 0 < N →
        Proposition1Solution (fun _ => 1) (P N) (W N) e 0 0 (interaction j) σ σ T ∧
        Theorem1 (P N) r e 0 0 (interaction j) T σ σ 1 ∧
        P N 0 =ᵐ[base N d] productDensity N (r 0) ∧
        particleKL (torusVolume d) (P N 0) (r 0) = 0 ∧
        ∀ s ∈ Icc 0 T, ExchangeableDensity (torusVolume d) (P N s) ∧
        (1 < N → ∀ k, 0 < k → ∀ b : Fin k ↪ Fin N,
          let q := marginalDensity (torusVolume d) b (P N s)
          let l := eLpNorm (q - productDensity k (r s)) 1 (base k d)
          let D := ∫ x, (q x - 1)^2 ∂base k d
          let H := absoluteKL (base k d) q
          let a := scale N k s
          ENNReal.ofReal (linearLower σ T * a) ≤ l ∧
          l ≤ ENNReal.ofReal (linearUpper T * a) ∧
          ENNReal.ofReal (lowerRate σ * a^2) ≤ H ∧ H ≤ ENNReal.ofReal D ∧
          D ≤ (linearUpper T * a)^2) := by
  intro r
  obtain ⟨P,W,h⟩ := (sharp_family j hT hσ e).2
  refine ⟨linearLower_pos hσ T,linearUpper_pos T,lowerRate_pos hσ,P,W,fun N hN => ?_⟩
  obtain ⟨hp,ht,hi,h₀,hx⟩ := h N hN
  refine ⟨hp,ht,hi,h₀,fun s hs => ⟨(hx s hs).1,fun hn k hk b => ?_⟩⟩
  obtain ⟨hl,hu⟩ := linear e.orthonormal hσ hp hT hn hs hk b
  exact ⟨hl,hu,marginal_entropy e.orthonormal hσ hp hT hn hs hk b⟩

theorem fixed_not_little_o (he : Orthonormal ℝ e) (hσ : 0 < σ) (hs : s ∈ Ioc 0 T)
    (hp : ∀ N, 0 < N → Proposition1Solution (fun _ => 1) (P N) (W N) e 0 0 (interaction j) σ σ T)
    (hk : 1 < k) :
    ¬ Tendsto (fun N : ℕ => (N : ℝ≥0∞) *
      marginalError (torusVolume d) k (P N s) (fun _ => 1)) atTop (𝓝 0) := by
  have hc := linearLower_pos hσ T
  have hu : 0 < (k:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hk)
  have hpos : 0 < ENNReal.ofReal (linearLower σ T * (min s 1 * ((k:ℝ)-1))) :=
    ENNReal.ofReal_pos.mpr (mul_pos hc (mul_pos (lt_min hs.1 one_pos) hu))
  intro ht
  apply hpos.not_ge
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop k] with N hn
  have hN := hk.trans_le hn
  have hN' := zero_lt_one.trans hN
  have h := (linear_error he hσ (hp N hN') (hs.1.trans_le hs.2) hN
    (Ioc_subset_Icc_self hs) (zero_lt_one.trans hk) hn).1
  rw [scale,← mul_div_assoc,← mul_div_assoc,ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hN'),
    ENNReal.ofReal_natCast] at h
  exact (ENNReal.div_le_iff' (Nat.cast_pos.mpr hN').ne' (ENNReal.natCast_ne_top N)).mp h

end Checks.Repulsion

end JabinWang
