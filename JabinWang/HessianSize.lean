import JabinWang.SobolevBounds

/-!
# Intrinsic growth rate of the spatial Hessian norms

The essential supremum in time is taken separately at each real
exponent. Thus the definition allows the exceptional set of times to
depend on the exponent, as in the Sobolev hypotheses of Theorem 1.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ} {P : ℝ → InteractionFields (Cell d) d} {t A : ℝ}

/-- The supremum of the componentwise Hessian norms divided by the
exponent. The extended value records whether the growth rate is finite. -/
noncomputable def hessianSize (P : ℝ → InteractionFields (Cell d) d) (t : ℝ) : ℝ≥0∞ :=
  ⨆ p : Ici (1 : ℝ), ⨆ k : Fin (d * d),
    essSup (fun s => eLpNorm ((P s).hess k) (ENNReal.ofReal p.val) (torusVolume d))
      (volume.restrict (Icc 0 t)) / ENNReal.ofReal p.val

private theorem hessianSize_le_iff :
    hessianSize P t ≤ ENNReal.ofReal A ↔
      ∀ p : ℝ, 1 ≤ p → ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ k,
        eLpNorm ((P s).hess k) (ENNReal.ofReal p) (torusVolume d) ≤ ENNReal.ofReal (p * A) := by
  unfold hessianSize
  simp only [iSup_le_iff, Subtype.forall, mem_Ici]
  refine forall_congr' fun p => forall_congr' fun hp => ?_
  have hp' := zero_lt_one.trans_le hp
  rw [ae_all_iff]
  refine forall_congr' fun k => ?_
  rw [ENNReal.div_le_iff' (ENNReal.ofReal_pos.mpr hp').ne' ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul hp'.le]
  exact ⟨fun h => (ENNReal.ae_le_essSup _).mono fun _ hs => hs.trans h,
    fun h => essSup_le_of_ae_le _ h⟩

/-- Any admissible slope is an upper bound for the intrinsic size. -/
theorem HessianSlope.size_le (h : HessianSlope P t A) (hA : 0 ≤ A) :
    hessianSize P t ≤ ENNReal.ofReal A := by
  refine hessianSize_le_iff.mpr fun p hp => ?_
  filter_upwards [h p hp] with s hs
  intro k
  exact (ENNReal.le_ofReal_iff_toReal_le (hs k).1.eLpNorm_ne_top
    (mul_nonneg (zero_le_one.trans hp) hA)).mpr (hs k).2

/-- Measurability of the Hessian slices and an intrinsic bound recover
both membership in each spatial Lᵖ space and the corresponding estimate. -/
theorem hessianSlope_iff_size_le
    (hh : ∀ k, Measurable (fun z : ℝ × Cell d => (P z.1).hess k z.2)) (hA : 0 ≤ A) :
    HessianSlope P t A ↔ hessianSize P t ≤ ENNReal.ofReal A := by
  refine ⟨fun h => h.size_le hA, fun h p hp => ?_⟩
  filter_upwards [hessianSize_le_iff.mp h p hp] with s hs
  intro k
  have hm : Measurable ((P s).hess k) := (hh k).comp measurable_prodMk_left
  refine ⟨⟨hm.aestronglyMeasurable, (hs k).trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hs k)).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (zero_le_one.trans hp) hA))

/-- The intrinsic slope itself is admissible whenever it is finite. -/
theorem hessianSlope_of_size
    (hh : ∀ k, Measurable (fun z : ℝ × Cell d => (P z.1).hess k z.2))
    (hs : hessianSize P t ≠ ⊤) : HessianSlope P t (hessianSize P t).toReal :=
  (hessianSlope_iff_size_le hh ENNReal.toReal_nonneg).mpr (ENNReal.ofReal_toReal hs).symm.le

end JabinWang
