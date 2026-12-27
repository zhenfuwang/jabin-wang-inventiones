import JabinWang.TaylorGreenQuadratic
import JabinWang.FluidLimit

/-!
# One Taylor–Green particle family for every target viscosity
-/

namespace JabinWang
namespace TaylorGreen

open MeasureTheory Set Filter Fluid SquareGreen
open Waves (k k_pos)
open scoped ContDiff Topology

noncomputable section

variable {σ T t : ℝ}


open Inviscid

variable {N : ℕ} {τ a : ℝ} {ρ : ℝ → (Fin N → Cell 2) → ℝ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {e : Fin 2 → E}

variable {ν : ℕ → ℝ}

theorem quadraticScale_tendsto (hν : Tendsto ν atTop (𝓝 σ)) :
    Tendsto (fun N => quadraticScale N σ (ν N)) atTop (𝓝 0) := by
  simpa only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] using
    tendsto_one_div_atTop_nhds_zero_nat.add ((hν.const_sub σ).pow 2)

theorem observations {C δ : ℝ} (e : OrthonormalBasis (Fin 2) ℝ E)
    (hσ : 0 ≤ σ) (hT : 0 < T) (hC : 0 ≤ C) (hd : 0 ≤ δ)
    (hρ : ProductEstimates ρ (density σ) T C δ) :
    Observations ρ (velocity σ) T scale C δ := by
  obtain ⟨v,c,M,U,G,h⟩ := smooth_comparison e hT hσ (by norm_num : (0 : ℝ) < 1/2)
    (reference hσ T) (density_equation σ hT)
  have hv := h.family.reference
  rw [← normalized_eq] at hv hρ
  exact (equation5 σ T).observe (velocity_smooth σ) (fun s _ => mean_velocity σ s)
    scale_pos hv hT hC hd hρ

/-- All reference viscosities have the same initial law. The particle
solutions and the constant are chosen before specifying a target. -/
theorem approximate_all (e : OrthonormalBasis (Fin 2) ℝ E) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ ν : ℕ → ℝ, (∀ N, 0 < N → 0 < ν N) →
      ∃ q, ∀ σ : ℝ, 0 ≤ σ →
        ParticleFamily q e (velocity σ) T scale C ν (fun N => quadraticScale N σ (ν N)) := by
  obtain ⟨L,_,h⟩ := quadratic_entropy e
  have hc := quadraticConstant_pos L hT
  refine ⟨_,hc,fun ν hp => ?_⟩
  have hx (N : ℕ) : ∃ q : ℝ → (Fin N → Cell 2) → ℝ,
      0 < N → ProductLaw q e (density 0 0) circulation (ν N) T := by
    by_cases hn : 0 < N
    · obtain ⟨q,hq⟩ := (h T hT 0 le_rfl _ (hp N hn) N hn).1
      exact ⟨q,fun _ => hq⟩
    exact ⟨0,fun hN => (hn hN).elim⟩
  choose q hq using hx
  refine ⟨q,fun σ hσ => ?_⟩
  have hl (N : ℕ) (hn : 0 < N) : ProductLaw (q N) e (density σ 0) circulation (ν N) T := by
    rw [initial_eq σ 0]
    exact hq N hn
  have hs (N : ℕ) (hn : 0 < N) := quadratic_estimates hT hσ hn (hl N hn)
    ((h T hT σ hσ _ (hp N hn) N hn).2 _ (hl N hn))
  refine ⟨fun N hn => ?_, fun N hn => ?_, fun N hn => ?_⟩
  · rw [normalized_eq,particle_kernel]
    exact hl N hn
  · rw [normalized_eq]
    exact hs N hn
  exact observations e hσ hT hc.le (by unfold quadraticScale; positivity) (hs N hn)

/-- The quadratic scale still applies for a limiting Euler flow. -/
theorem joint_limit (e : OrthonormalBasis (Fin 2) ℝ E) (hT : 0 < T) (hσ : 0 ≤ σ)
    (hp : ∀ N, 0 < N → 0 < ν N) (hν : Tendsto ν atTop (𝓝 σ)) :
    ∃ C q, 0 < C ∧
      ParticleFamily q e (velocity σ) T scale C ν (fun N => quadraticScale N σ (ν N)) ∧
      FluidLimit q (velocity σ) T scale (fun N => quadraticScale N σ (ν N)) := by
  obtain ⟨C,hC,h⟩ := approximate_all e hT
  obtain ⟨q,hq⟩ := h ν hp
  exact ⟨C,q,hC,hq σ hσ,(hq σ hσ).converges (quadraticScale_tendsto hν)⟩

end

end TaylorGreen

end JabinWang
