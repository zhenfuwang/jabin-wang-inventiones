import JabinWang.L1Dual
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Duality for a finite sum of L¹ spaces

Use the sum norm on the gradient so the estimate for each component
of the representing vector field has the same constant.
-/

namespace JabinWang
open MeasureTheory Filter Finset WithLp
open scoped ENNReal

abbrev L1Vector (d : ℕ) {X : Type*} [MeasurableSpace X] (μ : Measure X) :=
  PiLp 1 fun _ : Fin d => Lp ℝ 1 μ

namespace L1Vector
variable {d : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem norm_sum (v : L1Vector d μ) : ‖v‖ = ∑ j, ‖v j‖ := by
  simpa using PiLp.norm_eq_sum (by simp : 0 < (1 : ℝ≥0∞).toReal) v

noncomputable def embed (j : Fin d) : Lp ℝ 1 μ →ₗᵢ[ℝ] L1Vector d μ where
  toFun f := toLp 1 (Pi.single j f)
  map_add' f g := by
    apply (WithLp.linearEquiv 1 ℝ _).injective
    change Pi.single j (f + g) = (Pi.single j f + Pi.single j g : Fin d → Lp ℝ 1 μ)
    exact Pi.single_add _ _ _
  map_smul' a f := by
    apply (WithLp.linearEquiv 1 ℝ _).injective
    change (Pi.single j (a • f) : Fin d → Lp ℝ 1 μ) = a • (Pi.single j f : Fin d → Lp ℝ 1 μ)
    exact Pi.single_smul (f := fun _ : Fin d => Lp ℝ 1 μ) j a f
  norm_map' f := PiLp.norm_toLp_single 1 (fun _ : Fin d => Lp ℝ 1 μ) j f

theorem decomposition (v : L1Vector d μ) : (∑ j, embed j (v j)) = v := by
  apply (WithLp.linearEquiv 1 ℝ _).injective
  rw [map_sum]
  change (∑ j, (Pi.single j (v j) : Fin d → Lp ℝ 1 μ)) = _
  funext i
  rw [sum_apply, sum_eq_single i]
  · simp
  · exact fun j _ h => Pi.single_eq_of_ne (Ne.symm h) _
  · simp

theorem dual [IsProbabilityMeasure μ] (F : L1Vector d μ →L[ℝ] ℝ) :
    ∃ v : Fin d → X → ℝ, (∀ j, MemLp (v j) ∞ μ) ∧ (∀ j, ∀ᵐ x ∂μ, |v j x| ≤ ‖F‖) ∧
      ∀ f : L1Vector d μ, (∀ j, MemLp (f j) 2 μ) →
        F f = ∑ j, ∫ x, v j x * f j x ∂μ := by
  let G := fun j => F.comp (embed j).toContinuousLinearMap
  have hn (j : Fin d) : ‖G j‖ ≤ ‖F‖ := by
    refine (G j).opNorm_le_bound (norm_nonneg _) fun f => ?_
    simpa only [LinearIsometry.norm_map] using F.le_opNorm (embed j f)
  choose v hv hb he using fun j => l1_dual_on_l2 (G j)
  refine ⟨v, hv, fun j => (hb j).mono fun _ hx => hx.trans (hn j), fun f hf => ?_⟩
  conv_lhs => rw [← decomposition f, map_sum]
  refine sum_congr rfl fun j _ => ?_
  have h := he j (f j) (hf j) (Lp.memLp (f j))
  have hh : (Lp.memLp (f j)).toLp _ = f j := Lp.ext (Lp.memLp (f j)).coeFn_toLp
  rw [hh] at h
  exact h

end L1Vector
end JabinWang
