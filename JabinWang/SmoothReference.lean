import JabinWang.FluxDomination
import JabinWang.TorusRegularity

/-!
# Verifying the reference regularity for smooth periodic solutions

On a compact time interval the density and the first two spatial
derivatives have a single uniform bound on the periodic cell. Their
classical derivatives are also the weak derivatives used in Theorem 1.
-/

namespace JabinWang
open MeasureTheory Set Finset
open scoped ENNReal ContDiff

variable {d : ℕ} {r : ℝ → Cell d → ℝ} {t c : ℝ}

structure SmoothReference (r : ℝ → Cell d → ℝ) (t c : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ (Function.uncurry r)
  periodic : ∀ s, ∀ b : Fin d → ℤ, Function.Periodic (r s) (fun j => (b j : ℝ))
  lower : ∀ s ∈ Icc 0 t, ∀ x, c ≤ r s x
  mass : ∀ s ∈ Icc 0 t, (∫ x, r s x ∂torusVolume d) = 1

noncomputable def classicalFields (r : ℝ → Cell d → ℝ) (s : ℝ) :
    InteractionFields (Cell d) d :=
  ⟨0, 0, fun j => cellPartial j (r s), fun k =>
    let j := finProdFinEquiv.symm k
    cellPartial j.2 (cellPartial j.1 (r s))⟩

theorem PeriodicTest.cellLpAt {φ : Cell d → ℝ} (h : PeriodicTest φ) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ᵐ x ∂torusVolume d, ‖φ x‖ ≤ M) (p : ℝ≥0∞) : CellLpAt φ p M := by
  have he : eLpNorm φ p (torusVolume d) ≤ ENNReal.ofReal M := by
    simpa using eLpNorm_le_of_ae_bound (p := p) hb
  exact ⟨h.1.continuous.measurable, h.2,
    ⟨h.1.continuous.aestronglyMeasurable, he.trans_lt ENNReal.ofReal_lt_top⟩,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hM)⟩

private theorem cell_family_bound {ι : Type*} [Fintype ι] {g : ι → ℝ × Cell d → ℝ}
    (hg : ∀ i, Continuous (g i)) (t : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ i, ∀ᵐ x ∂torusVolume d,
      ‖g i (s, x)‖ ≤ C := by
  choose B hB using fun i => continuous_cell_bound (hg i) t
  refine ⟨∑ i, |B i|, sum_nonneg (fun _ _ => abs_nonneg _), ?_⟩
  filter_upwards [ae_all_iff.mpr hB] with s hs
  exact fun i => (hs i).mono fun _ hx => hx.trans ((le_abs_self _).trans
    (single_le_sum (fun j _ => abs_nonneg (B j)) (mem_univ i)))

namespace SmoothReference

theorem slice (h : SmoothReference r t c) (s : ℝ) : PeriodicTest (r s) :=
  ⟨h.smooth.comp (contDiff_const.prodMk contDiff_id), h.periodic s⟩

/-- The derivative estimates also hold for signed functions of arbitrary mass. -/
theorem fields_of_slices (t : ℝ) (hsmooth : ContDiff ℝ ∞ (Function.uncurry r))
    (hslice : ∀ s, PeriodicTest (r s)) :
    ∃ M, 0 ≤ M ∧ ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ p : ℝ≥0∞,
      CellLpAt (r s) p M ∧ (∀ j, CellLpAt ((classicalFields r s).grad j) p M) ∧
        (∀ k, CellLpAt ((classicalFields r s).hess k) p M) := by
  have hg (j : Fin d) : Continuous (fun z : ℝ × Cell d => (classicalFields r z.1).grad j z.2) :=
    (smooth_cell_partial hsmooth j).continuous
  have hh (k : Fin (d * d)) : Continuous (fun z : ℝ × Cell d =>
      (classicalFields r z.1).hess k z.2) := by
    let j := finProdFinEquiv.symm k
    exact (smooth_cell_partial (smooth_cell_partial hsmooth j.1) j.2).continuous
  obtain ⟨A, ha⟩ := continuous_cell_bound hsmooth.continuous t
  obtain ⟨B, hB, hb⟩ := cell_family_bound hg t
  obtain ⟨C, hC, hc⟩ := cell_family_bound hh t
  let M := |A| + B + C
  have hM : 0 ≤ M := by unfold M; positivity
  have h₁ : A ≤ M := by unfold M; linarith [le_abs_self A]
  have h₂ : B ≤ M := by unfold M; linarith [abs_nonneg A]
  have h₃ : C ≤ M := by unfold M; linarith [abs_nonneg A]
  refine ⟨M, hM, ?_⟩
  filter_upwards [ha, hb, hc] with s hs hs' hs''
  have hp := hslice s
  refine fun p => ⟨hp.cellLpAt hM (hs.mono fun _ hx => hx.trans h₁) p,
    fun j => (hp.partial j).cellLpAt hM ((hs' j).mono fun _ hx => hx.trans h₂) p, ?_⟩
  intro k
  let j := finProdFinEquiv.symm k
  exact ((hp.partial j.1).partial j.2).cellLpAt hM ((hs'' k).mono fun _ hx => hx.trans h₃) p

theorem fields (h : SmoothReference r t c) :
    ∃ M, 0 ≤ M ∧ ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ p : ℝ≥0∞,
      CellLpAt (r s) p M ∧ (∀ j, CellLpAt ((classicalFields r s).grad j) p M) ∧
        (∀ k, CellLpAt ((classicalFields r s).hess k) p M) :=
  fields_of_slices t h.smooth h.slice

theorem sobolev_of_slices (t : ℝ) (hsmooth : ContDiff ℝ ∞ (Function.uncurry r))
    (hslice : ∀ s, PeriodicTest (r s)) :
    ∃ M, 0 ≤ M ∧ ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ p : ℝ≥0∞, TorusSobolevAt (r s) p M := by
  obtain ⟨M, hM, hf⟩ := fields_of_slices t hsmooth hslice
  refine ⟨M, hM, ?_⟩
  filter_upwards [hf] with s hs
  intro p
  obtain ⟨ha, hb, hc⟩ := hs p
  exact ⟨ha, (classicalFields r s).grad, (classicalFields r s).hess,
    fun j => ⟨hb j, fun _ hψ => (hslice s).parts hψ j⟩,
    fun k => ⟨hc k, fun _ hψ => ((hslice s).partial _).parts hψ _⟩⟩

theorem regularity (h : SmoothReference r t c) (ht : 0 ≤ t) : TorusReference r t c := by
  obtain ⟨M, hM, hf⟩ := sobolev_of_slices t h.smooth h.slice
  refine ⟨h.smooth.continuous.measurable, h.periodic 0, h.mass 0 (left_mem_Icc.mpr ht),
    (ae_restrict_mem measurableSet_Icc).mono fun s hs => ae_of_all _ (h.lower s hs),
    fun p _ => ⟨M, hM, hf.mono fun _ hs => hs (ENNReal.ofReal p)⟩⟩

theorem spatial_of_slices (t : ℝ) (hsmooth : ContDiff ℝ ∞ (Function.uncurry r))
    (hslice : ∀ s, PeriodicTest (r s)) :
    ∃ M, 0 ≤ M ∧ ∀ᵐ s ∂volume.restrict (Icc 0 t), SpatialSobolev (r s) (classicalFields r s) M := by
  obtain ⟨M, hM, hf⟩ := fields_of_slices t hsmooth hslice
  refine ⟨M, hM, ?_⟩
  filter_upwards [hf] with s hs
  obtain ⟨ha, hb, hc⟩ := hs (((d + 1 : ℕ) : ℝ≥0∞) * 2)
  exact ⟨ha.at_embedding, fun j => (hb j).at_embedding, fun k => (hc k).at_embedding,
    fun j => (torusPartial_iff ha.at_embedding (hb j).at_embedding).mp
      (fun _ hψ => (hslice s).parts hψ j),
    fun k => (torusPartial_iff (hb _).at_embedding (hc k).at_embedding).mp
      (fun _ hψ => ((hslice s).partial _).parts hψ _)⟩

theorem slab (h : SmoothReference r t c) :
    ∃ M, SobolevSlab r (classicalFields r) t c M := by
  obtain ⟨M, _, hf⟩ := spatial_of_slices t h.smooth h.slice
  exact ⟨M, h.smooth.continuous.measurable, hf,
    (ae_restrict_mem measurableSet_Icc).mono fun s hs => ae_of_all _ (h.lower s hs),
    (ae_restrict_mem measurableSet_Icc).mono h.mass⟩

end SmoothReference
end JabinWang
