import Checks.RepulsionEntropy

/-!
# A family attaining the particle order in Theorem 1 from product data
-/

namespace JabinWang
namespace Checks.Repulsion

open MeasureTheory Set Finset Real RepulsivePotential
open scoped ENNReal RealInnerProductSpace ContDiff

variable {N d : ℕ} {σ T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E}

theorem existence (j : Fin d) (hT : 0 < T) (hσ : 0 < σ)
    (e : OrthonormalBasis (Fin d) ℝ E) (hN : 0 < N) :
    ∃ (ρ : ℝ → (Fin N → Cell d) → ℝ) (w : Fin N → ℝ × (Fin N → Cell d) → E),
      Proposition1Solution (fun _ => 1) ρ w e 0 0 (interaction j) σ σ T := by
  have hk := (repulsive_pair j).membership
  apply proposition1 hN hT hσ le_rfl e hk.1 hk.2 (zero_field e) MemLp.zero
  · exact ae_of_all _ fun _ => zero_le_one
  · simp
  · simp [absoluteKL, densityKL]

/-- No initial entropy or diffusivity mismatch contributes to this
example. The constants work simultaneously for every positive time
on the chosen interval and every particle count at least two. -/
theorem sharp_family (j : Fin d) (hT : 0 < T) (hσ : 0 < σ)
    (e : OrthonormalBasis (Fin d) ℝ E) :
    let r := fun (_ : ℝ) (_ : Cell d) => (1 : ℝ)
    0 < lowerRate σ ∧
    ∃ (P : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ)
      (W : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell d) → E),
      ∀ N, 0 < N →
        Proposition1Solution (fun _ => 1) (P N) (W N) e 0 0 (interaction j) σ σ T ∧
        Theorem1 (P N) r e 0 0 (interaction j) T σ σ 1 ∧
        P N 0 =ᵐ[base N d] productDensity N (r 0) ∧
        particleKL (torusVolume d) (P N 0) (r 0) = 0 ∧
        ∀ s ∈ Icc 0 T, ExchangeableDensity (torusVolume d) (P N s) ∧
          (1 < N →
            let H := particleKL (torusVolume d) (P N s) (r s)
            ENNReal.ofReal (lowerRate σ * (min s 1)^2 / N) ≤ H ∧
            H ≤ ENNReal.ofReal (upperRate σ * (min s 1)^2 / N)) := by
  intro r
  obtain ⟨hk,hd,hr,hf⟩ := comparison j hT σ e
  choose! P W hp using fun (N : ℕ) (hn : 0 < N) => existence j hT hσ e hn
  refine ⟨lowerRate_pos hσ,P,W,fun N hN => ?_⟩
  have h := hp N hN
  obtain ⟨hi,h₀⟩ := initial_product h
  have ht := theorem1_compact hN hT hσ le_rfl zero_lt_one e hk hd (zero_field e) hr hf
    ⟨W N,h.toCompactEntropySolution⟩
  exact ⟨h,ht,hi,h₀,fun s hs => ⟨h.symmetric (fun _ => ae_eq_refl _) s hs,
    fun hn => entropy hn hσ e.orthonormal h hs⟩⟩

open Filter
open scoped Topology

/-- At every positive time multiplying the normalized entropy by
N leaves a strictly positive lower bound, for any such choice of
solutions. -/
theorem not_little_o {j : Fin d} {e : Fin d → E}
    {P : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ}
    {W : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell d) → E}
    (he : Orthonormal ℝ e) (hσ : 0 < σ) (hs : s ∈ Ioc 0 T)
    (hp : ∀ N, 0 < N →
      Proposition1Solution (fun _ => 1) (P N) (W N) e 0 0 (interaction j) σ σ T) :
    ¬ Tendsto (fun N : ℕ => (N : ℝ≥0∞) * particleKL (torusVolume d) (P N s) (fun _ => 1))
      atTop (𝓝 0) := by
  have hpos : 0 < ENNReal.ofReal (lowerRate σ * (min s 1)^2) :=
    ENNReal.ofReal_pos.mpr (mul_pos (lowerRate_pos hσ) (pow_pos (lt_min hs.1 zero_lt_one) _))
  intro ht
  apply hpos.not_ge
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_gt_atTop 1] with N hn
  have hN := zero_lt_one.trans hn
  have hd := (entropy hn hσ he (hp N hN) (Ioc_subset_Icc_self hs)).1
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hN), ENNReal.ofReal_natCast] at hd
  exact (ENNReal.div_le_iff' (Nat.cast_pos.mpr hN).ne' (ENNReal.natCast_ne_top N)).mp hd

end Checks.Repulsion

end JabinWang
