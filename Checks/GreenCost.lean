import Checks.StableShear
import JabinWang.ShearPairCost

/-!
# Logarithmic costs and a critical three-dimensional integral
-/

namespace JabinWang

namespace Checks.ShearBoundary

open MeasureTheory Filter Set Shear Waves
open scoped ENNReal Topology

noncomputable section


open Shear.Green

variable {N : ℕ} {b : ℝ}

theorem planar_kernel (x y : Cell 2) (h : separation x y ≠ 0) :
    singular x y = ENNReal.ofReal (Real.log 5 - Real.log (separation x y)) := by
  norm_num [singular,h,poleOrder,Green.ceiling]

theorem planar_finite (hN : 0 < N) {p : State N 2 → ℝ}
    (hp : FiniteEntropyDensity (base N 2) p) {g : Cell 2 → ℝ} (hg : Speed g) :
    ∀ i, interactionCost p g i < ⊤ := by
  have h := admissible_low (by decide) hN hp hg
  rw [admissible_cost_iff (by decide) hp hg.measurable hg.integrable,
    finiteCost_iff (by decide) hp hg.measurable hg.integrable] at h
  exact h

theorem cost_threshold (hN : 0 < N) (hb : 0 ≤ b) (hd : b < 3) :
    (∀ i, interactionCost (initial N 3 b) (profile 1 (5/2)) i < ⊤) ↔ b < 5/2 := by
  have hg := speed_of_divergence basis divergence_free
  have hp := (initial_finite hN (by decide : 0 < 3) hb (by simpa using hd)).1
  rw [← finiteCost_iff (by decide) hp hg.measurable hg.integrable,
    ← admissible_cost_iff (by decide) hp hg.measurable hg.integrable]
  exact exposure hN one_pos one_pos hb hd

theorem cost_diverges (hN : 0 < N) :
    ∃ i, interactionCost (data N) (profile 1 (5/2)) i = ⊤ := by
  by_contra! h
  exact lt_irrefl _ ((cost_threshold (b := 5/2) hN (by norm_num) (by norm_num)).mp
    fun i => lt_top_iff_ne_top.mpr (h i))

theorem cost_unchanged (hN : 0 < N) (hb : 0 ≤ b) (hd : b < 3) :
    (∀ i, interactionCost (tilted N 3 b) (profile 1 (5/2)) i < ⊤) ↔ b < 5/2 := by
  have he := tilted_site (N := N) (by decide : 0 < 3) hb (by simpa using hd)
  simp only [interactionCost,he]
  exact cost_threshold hN hb hd

end

end Checks.ShearBoundary

end JabinWang
