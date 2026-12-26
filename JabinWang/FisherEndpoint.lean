import JabinWang.EntropyBudget

/-!
# Finite Fisher information on the closed time interval

A uniform budget at almost every endpoint controls the extended
integral on the full interval. Exhausting by rational endpoints strictly
below the last time also recovers measurability on the whole slab.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
  {m : Measure X} [SigmaFinite m] {t s : ℝ}

/-- Bounds on initial intervals at almost every endpoint control a
nonnegative space-time integral through the final time. -/
theorem prefix_bound_closed {g : ℝ × X → E} {b : ℝ × X → ℝ≥0∞} {C : ℝ≥0∞}
    (ht : 0 < t)
    (h : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      AEStronglyMeasurable g ((volume.restrict (Ioc 0 s)).prod m) ∧
        (∫⁻ z, b z ∂(volume.restrict (Ioc 0 s)).prod m) ≤ C) :
    AEStronglyMeasurable g ((volume.restrict (Ioc 0 t)).prod m) ∧
      (∫⁻ z, b z ∂(volume.restrict (Ioc 0 t)).prod m) ≤ C := by
  let A := {q : ℚ // (q : ℝ) < t}
  let S := fun q : A => Ioc 0 (q.val : ℝ) ×ˢ (univ : Set X)
  have hd : Directed (· ⊆ ·) S := by
    intro p q
    rcases le_total (p.val : ℝ) (q.val : ℝ) with h | h
    · exact ⟨q, prod_mono (Ioc_subset_Ioc_right h) (Subset.refl _), Subset.refl _⟩
    · exact ⟨p, Subset.refl _, prod_mono (Ioc_subset_Ioc_right h) (Subset.refl _)⟩
  have he : ⋃ q, S q = Ioo 0 t ×ˢ (univ : Set X) := by
    ext z
    rw [mem_iUnion]
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨⟨hq.1.1, hq.1.2.trans_lt q.property⟩, trivial⟩
    · intro hz
      obtain ⟨q, hq, hqt⟩ := exists_rat_btwn hz.1.2
      exact ⟨⟨q, hqt⟩, ⟨hz.1.1, hq.le⟩, trivial⟩
  have ha (q : A) :
      AEStronglyMeasurable g ((volume.prod m).restrict (S q)) ∧
        (∫⁻ z in S q, b z ∂volume.prod m) ≤ C := by
    obtain ⟨s, hs, hs'⟩ := (Measure.dense_of_ae (ae_imp_of_ae_restrict h)).exists_mem_open
      isOpen_Ioo (nonempty_Ioo.mpr (max_lt ht q.property))
    obtain ⟨hs0, hqs⟩ := max_lt_iff.mp hs'.1
    obtain ⟨hg, hb⟩ := hs ⟨hs0.le, hs'.2.le⟩
    have hm : (volume.prod m).restrict (S q) ≤ (volume.restrict (Ioc 0 s)).prod m := by
      rw [Measure.restrict_prod_eq_prod_univ]
      exact Measure.restrict_mono (prod_mono (Ioc_subset_Ioc_right hqs.le) (Subset.refl _)) le_rfl
    exact ⟨hg.mono_measure hm, (lintegral_mono' hm le_rfl).trans hb⟩
  rw [← restrict_Ioo_eq_restrict_Ioc, Measure.restrict_prod_eq_prod_univ, ← he,
    setLIntegral_iUnion_of_directed b hd]
  exact ⟨AEStronglyMeasurable.iUnion fun q => (ha q).1, iSup_le fun q => (ha q).2⟩

variable {N d : ℕ} {ρ : ℝ → (Fin N → Cell d) → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E}

theorem FisherData.restrict (h : FisherData ρ w t) (hs : s ≤ t) : FisherData ρ w s := by
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  have hm : (volume.restrict (Ioc 0 s)).prod m ≤ (volume.restrict (Ioc 0 t)).prod m := by
    rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_prod_eq_prod_univ]
    exact Measure.restrict_mono (prod_mono (Ioc_subset_Ioc_right hs) (Subset.refl _)) le_rfl
  exact ⟨fun i => (h.measurable i).mono_measure hm, fun i => ae_mono hm (h.vacuum i),
    fun i => (h.fisher i).mono_measure hm⟩

theorem ProbabilityData.fisher_closed (h : ProbabilityData ρ t) (ht : 0 < t)
    {C : ℝ} (hf : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      FisherData ρ w s ∧ (totalFisher ρ w s).toReal ≤ C) : FisherData ρ w t := by
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  have hb (i : Fin N) :
      AEStronglyMeasurable (w i) ((volume.restrict (Ioc 0 t)).prod m) ∧
      (∫⁻ z, fisherIntegrand (ρ z.1 z.2) (w i z) ∂(volume.restrict (Ioc 0 t)).prod m) ≤
        ENNReal.ofReal C := by
    apply prefix_bound_closed ht
    filter_upwards [hf, ae_restrict_mem measurableSet_Icc] with s hs hst
    have hfin := (totalFisher_finite_iff h.measurable (h.nonneg_prefix hst.2)
      hs.1.measurable).mpr hs.1
    have hle : totalFisher ρ w s ≤ ENNReal.ofReal C := by
      rw [← ENNReal.ofReal_toReal hfin]
      exact ENNReal.ofReal_le_ofReal hs.2
    exact ⟨hs.1.measurable i,
      (Finset.single_le_sum (f := fun j => ∫⁻ z, fisherIntegrand (ρ z.1 z.2) (w j z)
        ∂(volume.restrict (Ioc 0 s)).prod m) (fun _ _ => bot_le) (Finset.mem_univ i)).trans hle⟩
  refine (totalFisher_finite_iff h.measurable (h.nonneg_prefix le_rfl) (fun i => (hb i).1)).mp ?_
  exact ENNReal.sum_ne_top.mpr fun i _ => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hb i).2

variable [InnerProductSpace ℝ E] {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ}
  {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ}
  {U : Fin d → Cell d → ℝ} {K σN : ℝ}

/-- The full Fisher integral is finite even if the input inequality is
only given at almost every time strictly below the final time. -/
theorem InteriorEntropySolution.fisher_closed (h : InteriorEntropySolution ρ w e F f κ σN t)
    (ht : 0 < t) (hσ : 0 < σN) (he : Orthonormal ℝ e)
    (hk : KernelSplit κ W U K) (hK : 0 ≤ K) (hF : BoundedDivergence F f e) :
    FisherData ρ w t := by
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  let L := (d * K) ^ 2 / (2 * σN) + divergenceSize f
  have hL : 0 ≤ L := add_nonneg (by positivity) ENNReal.toReal_nonneg
  have hρ := (h.weak ht.le).toProbabilityData
  apply hρ.fisher_closed ht (C := (logPairing m (ρ 0) (ρ 0) + N * t * L) / (σN / 2))
  filter_upwards [h.fisher, h.entropy_budget hσ he hk hK hF, ae_restrict_mem measurableSet_Icc]
    with s hf hb hs
  refine ⟨hf, ?_⟩
  rw [hf.totalFisher_toReal h.measurable (hρ.nonneg_prefix hs.2),
    ← scoreEnergy_densityScore h.measurable h.nonneg, le_div_iff₀ (half_pos hσ)]
  have hp : 0 ≤ logPairing m (ρ s) (ρ s) :=
    ENNReal.toReal_nonneg.trans_eq (absoluteKL_formula (ae_of_all _ (h.nonneg s)) (h.mass s hs)).2
  have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs.2
    (Nat.cast_nonneg N : (0 : ℝ) ≤ N)) hL
  change logPairing m (ρ s) (ρ s) + σN / 2 * scoreEnergy (particleLaw m ρ s) (densityScore ρ w) ≤
    logPairing m (ρ 0) (ρ 0) + N * s * L at hb
  linarith only [hb, hp, hle]

end JabinWang
