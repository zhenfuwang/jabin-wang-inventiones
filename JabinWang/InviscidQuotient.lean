import JabinWang.InviscidLaplacian
import JabinWang.PeriodicParts
import JabinWang.WeakLogChain

/-!
# Testing a cell divergence against a quotient

The positive denominator has bounded first weak derivatives. Testing
against a smooth function divided by this denominator gives the
quadratic correction in the logarithmic heat equation.
-/

namespace JabinWang.Inviscid
open MeasureTheory Finset
open scoped ENNReal

variable {d : ℕ} {p k ψ : Cell d → ℝ} {G V : Fin d → Cell d → ℝ} {B c : ℝ}

structure RegularSlice (p : Cell d → ℝ) (G : Fin d → Cell d → ℝ) (c B : ℝ) : Prop
    extends TorusW11 p G where
  continuous : Continuous p
  lower : ∀ x, c ≤ p x
  measurable : ∀ j, Measurable (G j)
  bound : ∀ j x, |G j x| ≤ B

theorem quotient_bound {x y : ℝ} (hc : 0 < c) (hy : c ≤ y) (hx : |x| ≤ B) :
    |x / y| ≤ B / c := by
  rw [abs_div, abs_of_pos (hc.trans_le hy)]
  exact div_le_div₀ ((abs_nonneg _).trans hx) hx hc hy

namespace RegularSlice

theorem weak_cover (h : RegularSlice p G c B) (j) :
    WeakPartial volume p (G j) (Pi.single j 1) :=
  (h.toTorusW11.weak j).weak_L1 h.periodic h.integrable (h.periodic_grad j) (h.integrable_grad j)

theorem inverse (h : RegularSlice p G c B) (hc : 0 < c) :
    MemLp (fun x => (p x)⁻¹) ∞ (torusVolume d) := by
  refine memLp_top_of_bound h.continuous.measurable.inv.aestronglyMeasurable c⁻¹
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hc.trans_le (h.lower x)))]
  exact inv_anti₀ hc (h.lower x)

theorem score (h : RegularSlice p G c B) (hc : 0 < c) (j) :
    MemLp (fun x => G j x / p x) ∞ (torusVolume d) :=
  memLp_top_of_bound ((h.measurable j).div h.continuous.measurable).aestronglyMeasurable
    (B / c) (ae_of_all _ fun x => quotient_bound hc (h.lower x) (h.bound j x))

theorem divide_test (h : RegularSlice p G c B) (hc : 0 < c) (hψ : PeriodicTest ψ)
    (hd : CellDivergence V k) :
    (∫ x, ψ x / p x * k x ∂torusVolume d) =
      -(∑ j, ∫ x, V j x * (cellPartial j ψ x / p x - (G j x / p x) * (ψ x / p x))
        ∂torusVolume d) := by
  have hq {φ : Cell d → ℝ} (hφ : PeriodicTest φ) :
      MemLp (fun x => φ x / p x) ∞ (torusVolume d) := by
    obtain ⟨A, ha⟩ := hφ.bounded
    exact memLp_top_of_bound (hφ.1.continuous.measurable.div
      h.continuous.measurable).aestronglyMeasurable (A / c)
        (ae_of_all _ fun x => quotient_bound hc (h.lower x) (ha x))
  have hper (b : Fin d → ℤ) : Function.Periodic (fun x => ψ x / p x) (fun j => (b j : ℝ)) :=
    fun x => by simp only [hψ.2 b x, h.periodic b x]
  let H := fun j x => cellPartial j ψ x / p x - (G j x / p x) * (ψ x / p x)
  have hi (j) : Integrable (H j) (torusVolume d) :=
    ((hq (hψ.partial j)).integrable le_top).sub
      (((h.score hc j).integrable le_top).mul_of_top_left (hq hψ))
  refine torus_L1_parts (G := H) hper ((hq hψ).integrable le_top) (fun j =>
    periodic_locallyIntegrable (fun b x => ?_) (hi j)) ?_ hd.bounded hd.integrable hd.parts
    (hd.integrable.mul_of_top_right (hq hψ))
  · simp only [H, (hψ.partial j).2 b x, h.periodic b x, h.periodic_grad j b x, hψ.2 b x]
  · intro j
    have hw : TorusPartial ψ (cellPartial j ψ) j := fun _ hφ => hψ.parts hφ j
    exact (hw.weak_L1 hψ.2 hψ.integrable (hψ.partial j).2 (hψ.partial j).integrable).div
      (h.weak_cover j) h.continuous (h.local_grad j) hψ.1.continuous.locallyIntegrable
      (hψ.partial j).1.continuous.locallyIntegrable hc h.lower (h.bound j)

end RegularSlice
end JabinWang.Inviscid
