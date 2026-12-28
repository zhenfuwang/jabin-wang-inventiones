import Checks.InitialShearBounds
import JabinWang.GrowingMarginals

/-!
# Strong chaos on arbitrarily long intervals with an infinite initial drift moment
-/

namespace JabinWang
namespace Checks.InitialShear

open MeasureTheory Set Real PeriodicFlow
open scoped ENNReal Topology RealInnerProductSpace

variable {N k : ℕ} {T σ s : ℝ}
  {ρ : ℝ → (Fin N → Cell 2) → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)}

open Existence Repulsion Filter

variable {P Q : ∀ N, ℝ → Config N 2 → ℝ}
  {W V : ∀ N, Fin N → SpaceTime N 2 → EuclideanSpace ℝ (Fin 2)}
  {L : ℕ → ℝ}

/-- The horizons may grow arbitrarily fast with the particle count.
No consistency between the representatives chosen at different N is needed. -/
def Family (P : ∀ N, ℝ → Config N 2 → ℝ)
    (W : ∀ N, Fin N → SpaceTime N 2 → EuclideanSpace ℝ (Fin 2))
    (σ : ℝ) (L : ℕ → ℝ) : Prop :=
  ∀ N, 0 < N → Evolution (P N) (W N) σ (L N)

theorem family (hL : ∀ N, 0 < N → 0 < L N) (hσ : 0 < σ) :
    ∃ P W, Family P W σ L := by
  choose! P W h using fun N (hn : 0 < N) => evolution hn (hL N hn) hσ
  exact ⟨P,W,h⟩

variable (h : Family P W σ L) (hL : ∀ N, 0 < N → 0 < L N) (hσ : 0 < σ)
include h hL hσ

theorem Family.chaos (hv : ∀ N, 0 < N → ParticleVersion (Q N) (P N) (L N)) :
    Tendsto (fun N => intervalKL (P N) (fun _ _ => 1) (L N)) atTop (𝓝 0) ∧
    Tendsto (fun N => essentialKL (Q N) (fun _ _ => 1) (L N)) atTop (𝓝 0) ∧
    ∀ m : ℕ → ℕ, (∀ᶠ N in atTop, 0 < m N) → Tendsto (fun N => (m N:ℝ) / N) atTop (𝓝 0) →
      Tendsto (fun N => intervalMarginalError (m N) (P N) (fun _ _ => 1) (L N)) atTop (𝓝 0) ∧
      Tendsto (fun N => essentialMarginalError (m N) (Q N) (fun _ _ => 1) (L N)) atTop (𝓝 0) := by
  have hb (N) (hN : 0 < N) := (h N hN).bounds hN hσ (hL N hN) (hv N hN)
  have ht : Tendsto (fun N : ℕ => cost σ / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun N : ℕ => ENNReal.ofReal (cost σ / N)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ht
  have hh : Tendsto (fun N => intervalKL (P N) (fun _ _ => 1) (L N)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
      (Eventually.of_forall fun _ => zero_le _)
      ((eventually_gt_atTop 0).mono fun N hn => (hb N hn).2.1)
  refine ⟨hh,hh.congr' ((eventually_gt_atTop 0).mono fun N hn => (hb N hn).1.symm),
    fun m hpos hm => ?_⟩
  have ha := (eventually_gt_atTop 0).and hpos
  have he (N : ℕ) (hn : 0 < N ∧ 0 < m N) := (hb N hn.1).2.2 (m N) hn.2
  have hk := tendsto_of_marginal_rate (ha.mono fun N hn => (he N hn).2) hm
  exact ⟨hk,hk.congr' (ha.mono fun N hn => (he N hn).1.symm)⟩

/-- Every sequence of weak solutions from the given data has finite
currents on the full intervals and divergent initial averages at every
label, even as its normalized entropy and marginal errors go to zero. -/
theorem Family.weak (ha : ∀ N, 0 < N → CompactEntropySolution (Q N) (V N) shearBasis
      (shearField singularProfile) 0 singularInteraction σ (L N))
    (hi : ∀ N, 0 < N → Q N 0 =ᵐ[base N 2] initial N 1) :
    (∀ N, 0 < N → Identifies (Q N) (P N) (V N) (W N) (L N) ∧
      ∀ i, Current (Q N) (L N) i) ∧
    Tendsto (fun N => essentialKL (Q N) (fun _ _ => 1) (L N)) atTop (𝓝 0) ∧
    ∀ m : ℕ → ℕ, (∀ᶠ N in atTop, 0 < m N) → Tendsto (fun N => (m N:ℝ) / N) atTop (𝓝 0) →
      Tendsto (fun N => essentialMarginalError (m N) (Q N) (fun _ _ => 1) (L N)) atTop (𝓝 0) := by
  have he (N) (hn : 0 < N) := (h N hn).unique _ _ (ha N hn) (hi N hn)
  obtain ⟨_,ht,hg⟩ := h.chaos hL hσ (fun N hn => (he N hn).version)
  exact ⟨fun N hn => ⟨he N hn,(h N hn).current (hL N hn) (he N hn).version⟩,
    ht,fun m hp hm => (hg m hp hm).2⟩

end Checks.InitialShear

end JabinWang
