import Checks.RepulsionProjection
import JabinWang.TraceMarginal
import JabinWang.ParticleSelection

/-!
# Propagation of correlations from the independent initial product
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

include hp in
theorem symmetric (hs : s ∈ Icc 0 T) : ExchangeableDensity (torusVolume d) (ρ s) :=
  hp.symmetric (fun _ => ae_eq_refl _) s hs

include hp in
theorem interval_eq_essential (k : ℕ) :
    intervalMarginalError k ρ (fun _ _ => 1) T = essentialMarginalError k ρ (fun _ _ => 1) T := by
  obtain ⟨_,ht⟩ := hp.traces
  exact ht.intervalMarginalError_eq hp.toProbabilityData
    ⟨uniformTraceReference d T, ae_eq_refl _, ae_of_all _ fun _ => ae_eq_refl _⟩ k

include he hσ hp

theorem signal_lower (hN : 1 < N) (hs : s ∈ Icc 0 T) (hk : 0 < k)
    (b : Fin k ↪ Fin N) :
    let m := marginalDensity (torusVolume d) b (ρ s)
    0 ≤ mean m (potential j) ∧
    16 * lowerRate σ * (min s 1)^2 * (((k:ℝ)-1) / N)^2 ≤ (mean m (potential j))^2 := by
  dsimp only
  obtain ⟨_,h⟩ := mode hN j
  have hz := h.mean_nonneg he hσ hp hs
  have hn : 0 < (N:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hN)
  have ht : 0 ≤ (k:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hk)
  have heq := projection (symmetric hp hs) (hp.mass s hs) hN hk b j
  have hq := (mul_nonneg (div_nonneg ht hn.le) hz).trans_eq heq.symm
  refine ⟨hq,?_⟩
  rw [heq,mul_pow]
  have hd := (h.gain_linear hσ hs.1).trans (h.mean_lower he hσ hp hs)
  have ha := h.strength
  have hb := h.exponent_pos hσ
  have hu := hs.1
  have hl := pow_le_pow_left₀ (by positivity) hd 2
  have hv := div_le_div_of_nonneg_left ht hn (sub_le_self _ zero_le_one)
  refine le_trans ?_ (mul_le_mul (pow_le_pow_left₀ (by positivity) hv 2) hl
    (sq_nonneg _) (sq_nonneg _))
  unfold lowerRate lowerConstant
  exact le_of_eq (by ring)

theorem marginal_lower (hN : 1 < N) (hs : s ∈ Icc 0 T) (hk : 0 < k)
    (b : Fin k ↪ Fin N) :
    ENNReal.ofReal (4 * lowerRate σ * (min s 1)^2 * (((k:ℝ)-1) / N)^2) ≤
      eLpNorm (marginalDensity (torusVolume d) b (ρ s) - productDensity k (fun _ => 1)) 1
        (base k d) := by
  obtain ⟨hq,hl⟩ := signal_lower he hσ hp hN hs hk b
  have hi := marginalDensity_nonneg (μ := torusVolume d) b (ae_of_all _ (hp.nonneg s))
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (distance_lower hk hi (marginalDensity_mass b (hp.mass s hs)) hq)
  linarith only [hl]

theorem marginal_upper (hN : 1 < N) (hs : s ∈ Icc 0 T) (hk : 0 < k) :
    marginalError (torusVolume d) k (ρ s) (fun _ => 1) ≤
      (2 * k * ENNReal.ofReal (upperRate σ * (min s 1)^2 / N)) ^ (1/2 : ℝ) := by
  have hh := (symmetric hp hs).marginalError_le hk (ae_of_all _ (hp.nonneg s))
    (hp.mass s hs) hp.measurable.of_uncurry_left (fun _ => zero_lt_one) measurable_const (by simp)
  exact hh.trans (ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left (entropy hN hσ he hp hs).2
    (by positivity)) (by norm_num))

theorem interval_bounds (hN : 1 < N) (hT : 0 ≤ T) (hk : 0 < k) (hkN : k ≤ N) :
    let I := intervalMarginalError k ρ (fun _ _ => 1) T
    ENNReal.ofReal (4 * lowerRate σ * (min T 1)^2 * (((k:ℝ)-1) / N)^2) ≤ I ∧
    I ≤ (2 * k * ENNReal.ofReal (upperRate σ * (min T 1)^2 / N)) ^ (1/2 : ℝ) := by
  intro I
  have ht := Set.right_mem_Icc.mpr hT
  refine ⟨(marginal_lower he hσ hp hN ht hk (Fin.castLEEmb hkN)).trans
    ((marginal_le_error _).trans (le_iSup₂_of_le T ht le_rfl)), ?_⟩
  have hu : 0 ≤ upperRate σ := (div_pos one_pos hσ).le.trans (le_max_left _ _)
  refine iSup₂_le fun s hs => (marginal_upper he hσ hp hN hs hk).trans ?_
  exact ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (le_min hs.1 zero_le_one) (min_le_min hs.2 le_rfl) _) hu)
        (Nat.cast_nonneg _))) (by positivity)) (by norm_num)

end Checks.Repulsion

end JabinWang
