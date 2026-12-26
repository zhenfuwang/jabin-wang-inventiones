import JabinWang.WeakReferenceExtension

/-!
# Periodic Sobolev data for the reference solution

We use the single exponent p = d + 1 for the spatial embedding. The
quantitative moment assumption for the entropy constant is separate.
Weak derivatives here are functions on individual time slices.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped ENNReal

variable {d : ℕ} {M T c : ℝ} {f : Cell d → ℝ}

/-- A representative of one periodic component of the Sobolev norm. -/
structure CellLp (f : Cell d → ℝ) (M : ℝ) : Prop where
  measurable : Measurable f
  periodic : ∀ b : Fin d → ℤ, Function.Periodic f (fun j => (b j : ℝ))
  mem : MemLp f ((d + 1 : ℕ) : ℝ≥0∞) (torusVolume d)
  bound : (eLpNorm f ((d + 1 : ℕ) : ℝ≥0∞) (torusVolume d)).toReal ≤ M

/-- The density and its weak derivatives through order two on one slice. -/
structure SpatialSobolev (f : Cell d → ℝ) (D : InteractionFields (Cell d) d)
    (M : ℝ) : Prop where
  density : CellLp f M
  grad : ∀ j, CellLp (D.grad j) M
  hess : ∀ k, CellLp (D.hess k) M
  weak : SpatialDerivatives f D

/-- Essential uniformity in time, with normalization and the lower bound
only at good times. The initial density is specified by the weak time equation. -/
structure SobolevSlab (r : ℝ → Cell d → ℝ) (P : ℝ → InteractionFields (Cell d) d)
    (T c M : ℝ) : Prop where
  measurable : Measurable (Function.uncurry r)
  spatial : ∀ᵐ s ∂volume.restrict (Icc 0 T), SpatialSobolev (r s) (P s) M
  lower : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ᵐ x ∂volume, c ≤ r s x
  mass : ∀ᵐ s ∂volume.restrict (Icc 0 T), (∫ x, r s x ∂torusVolume d) = 1

theorem CellLp.power (h : CellLp f M) :
    Integrable (fun x => |f x| ^ (d + 1)) (torusVolume d) ∧
      (∫ x, |f x| ^ (d + 1) ∂torusVolume d) ≤ M ^ (d + 1) := by
  have hn : d + 1 ≠ 0 := Nat.succ_ne_zero _
  have hi : 0 ≤ ∫ x, |f x| ^ (d + 1) ∂torusVolume d :=
    integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _
  refine ⟨by simpa only [Real.norm_eq_abs] using h.mem.integrable_norm_pow hn, ?_⟩
  refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ ENNReal.toReal_nonneg h.bound (d + 1))
  rw [h.mem.eLpNorm_eq_integral_rpow_norm (by exact_mod_cast hn) (by simp),
    ENNReal.toReal_natCast]
  simp only [Real.rpow_natCast, Real.norm_eq_abs]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hi _), Real.rpow_inv_natCast_pow hi hn]

/-- The cell has measure one, so no volume factor enters the L¹ bound. -/
theorem CellLp.first (h : CellLp f M) :
    Integrable f (torusVolume d) ∧ (∫ x, ‖f x‖ ∂torusVolume d) ≤ M := by
  have hp : (1 : ℝ≥0∞) ≤ ((d + 1 : ℕ) : ℝ≥0∞) := by simp
  have hi := h.mem.integrable hp
  refine ⟨hi, ?_⟩
  have he := ENNReal.toReal_mono h.mem.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le hp h.mem.aestronglyMeasurable)
  rw [eLpNorm_one_eq_lintegral_enorm, ← integral_norm_eq_lintegral_enorm hi.aestronglyMeasurable] at he
  exact he.trans h.bound

/-- A measurable set of good times can be chosen even when the condition
on a single slice is not itself known to be measurable. -/
theorem goodTimes {p : ℝ → Prop} (h : ∀ᵐ s ∂volume.restrict (Icc 0 T), p s) :
    ∃ S : Set ℝ, MeasurableSet S ∧ (∀ᵐ s ∂volume.restrict (Icc 0 T), s ∈ S) ∧
      ∀ s ∈ S, p s := by
  obtain ⟨B, hsub, hm, hB⟩ := exists_measurable_superset_of_null
    (show (volume.restrict (Icc 0 T)) {s | ¬p s} = 0 from h)
  refine ⟨Bᶜ, hm.compl, ?_, fun s hs => by_contra fun hn => hs (hsub hn)⟩
  simpa only [ae_iff, mem_compl_iff, not_not, setOf_mem_eq] using hB

end JabinWang
