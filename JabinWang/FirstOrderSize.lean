import JabinWang.MeanVelocity

/-!
# First-order size of the reference solution

The auxiliary Sobolev bound at exponent `d + 1` can be replaced by a
quantity determined by the uniform first-order bound and the growth rate
of the Hessian norms. This keeps the auxiliary bound out of the final
constant in Theorem 1.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ} {r : ℝ → Cell d → ℝ} {P : ℝ → InteractionFields (Cell d) d}
  {t c M G A : ℝ}

/-- A common essential bound for the density and its first derivatives. -/
def FirstOrderBound (r : ℝ → Cell d → ℝ) (P : ℝ → InteractionFields (Cell d) d)
    (t G : ℝ) : Prop :=
  ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ᵐ x ∂torusVolume d,
    |r s x| ≤ G ∧ ∀ j, |(P s).grad j x| ≤ G

theorem SobolevSlab.firstOrderBound (hr : SobolevSlab r P t c M) (hM : 0 ≤ M) :
    ∃ G, 0 ≤ G ∧ FirstOrderBound r P t G := by
  obtain ⟨B, hb⟩ := hr.bounded_density_grad hM
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  filter_upwards [hb] with s hs
  filter_upwards [ae_restrict_of_ae hs] with x hx
  exact ⟨hx.1.trans (le_max_right _ _), fun j => (hx.2 j).trans (le_max_right _ _)⟩

private theorem CellLp.resize_of_bound {f : Cell d → ℝ} {B : ℝ} (hf : CellLp f M)
    (hG : 0 ≤ G) (hB : G ≤ B) (hb : ∀ᵐ x ∂torusVolume d, |f x| ≤ G) :
    CellLp f B := by
  refine ⟨hf.measurable, hf.periodic, hf.mem, ?_⟩
  have he : eLpNorm f ((d + 1 : ℕ) : ℝ≥0∞) (torusVolume d) ≤ ENNReal.ofReal G := by
    have hn : ∀ᵐ x ∂torusVolume d, ‖f x‖ ≤ G := by simpa only [Real.norm_eq_abs] using hb
    simpa only [measure_univ, ENNReal.one_rpow, one_mul] using
      eLpNorm_le_of_ae_bound (p := ((d + 1 : ℕ) : ℝ≥0∞)) hn
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans
    ((ENNReal.toReal_ofReal hG).trans_le hB)

/-- At the single Sobolev exponent, the Hessian requires only one
of the almost-everywhere estimates supplied by `HessianSlope`. -/
theorem SobolevSlab.resize (hr : SobolevSlab r P t c M) (hG : 0 ≤ G)
    (hg : FirstOrderBound r P t G) (hh : HessianSlope P t A) :
    SobolevSlab r P t c (max G (((d + 1 : ℕ) : ℝ) * A)) := by
  have hh' := hh ((d + 1 : ℕ) : ℝ) (by exact_mod_cast Nat.succ_pos d)
  simp only [ENNReal.ofReal_natCast] at hh'
  refine ⟨hr.measurable, ?_, hr.lower, hr.mass⟩
  filter_upwards [hr.spatial, hg, hh'] with s hs hgs hhs
  refine ⟨hs.density.resize_of_bound hG (le_max_left _ _) (hgs.mono fun _ hx => hx.1),
    fun j => (hs.grad j).resize_of_bound hG (le_max_left _ _) (hgs.mono fun _ hx => hx.2 j),
    ?_, hs.weak⟩
  exact fun k => ⟨(hs.hess k).measurable, (hs.hess k).periodic,
    (hhs k).1, (hhs k).2.trans (le_max_right _ _)⟩

/-- The essential first-order norm, using the maximum of the component
norms. The extra unit in the estimate below permits a near-minimizer. -/
noncomputable def firstOrderSize (r : ℝ → Cell d → ℝ)
    (P : ℝ → InteractionFields (Cell d) d) (t : ℝ) : ℝ :=
  sInf {G | 0 ≤ G ∧ FirstOrderBound r P t G}

theorem firstOrderSize_nonneg (r : ℝ → Cell d → ℝ)
    (P : ℝ → InteractionFields (Cell d) d) (t : ℝ) : 0 ≤ firstOrderSize r P t :=
  Real.sInf_nonneg fun _ h => h.1

/-- Quantitative size at the embedding exponent with no dependence on
the choice of an auxiliary bound for the Sobolev slices. -/
noncomputable def referenceSize (r : ℝ → Cell d → ℝ)
    (P : ℝ → InteractionFields (Cell d) d) (t A : ℝ) : ℝ :=
  max (firstOrderSize r P t + 1) (((d + 1 : ℕ) : ℝ) * A)

theorem SobolevSlab.intrinsic (hr : SobolevSlab r P t c M) (hM : 0 ≤ M)
    (hh : HessianSlope P t A) :
    0 ≤ referenceSize r P t A ∧ SobolevSlab r P t c (referenceSize r P t A) := by
  have hp := add_nonneg (firstOrderSize_nonneg r P t) zero_le_one
  refine ⟨hp.trans (le_max_left _ _), hr.resize hp ?_ hh⟩
  obtain ⟨G, ⟨_, hg⟩, hlt⟩ := exists_lt_of_csInf_lt
    (show {G | 0 ≤ G ∧ FirstOrderBound r P t G}.Nonempty from hr.firstOrderBound hM)
    (show firstOrderSize r P t < firstOrderSize r P t + 1 by linarith)
  filter_upwards [hg] with s hs
  filter_upwards [hs] with x hx
  exact ⟨hx.1.trans hlt.le, fun j => (hx.2 j).trans hlt.le⟩

end JabinWang
