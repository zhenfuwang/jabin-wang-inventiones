import JabinWang.ReferenceSlab

/-!
# Regular extension of the reference density

The extension has the required weak partial derivatives across both
time endpoints. Its derivative fields agree with the original data on
the closed interval and inherit exponential moments from the spatial
Hessian bound. The PDE itself is used only on the original slab.
-/

namespace JabinWang
open MeasureTheory Set Filter

variable {d : ℕ} {E : Type*} {t a c G A L B : ℝ}
  {r : ℝ → Cell d → ℝ} {P : ℝ → InteractionFields (Cell d) d}
  {R : ReferenceEquation (Cell d) E}

/-- Compactness of the closed cell and spatial periodicity give a
global upper bound in space, uniformly up to the time endpoints. -/
theorem ReferenceSlab.bounded (h : ReferenceSlab r P R t) :
    ∃ C, ∀ s ∈ Icc 0 t, ∀ x, ‖r s x‖ ≤ C := by
  let K := Icc (0 : Cell d) 1
  have hK : IsCompact K := isCompact_Icc
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := t)).prod hK).exists_bound_of_continuousOn
    (h.continuous.mono (prod_mono (Subset.refl _) (subset_univ K)))
  refine ⟨C, fun s hs x => ?_⟩
  let y := fun j => Int.fract (x j)
  have hy : y ∈ K :=
    ⟨fun j => Int.fract_nonneg _, fun j => (Int.fract_lt_one _).le⟩
  have hx := h.periodic s hs (fun j => ⌊x j⌋) y
  have heq : y + (fun j => (⌊x j⌋ : ℝ)) = x := by
    funext j
    simp only [Pi.add_apply, y, Int.fract, sub_add_cancel]
  rw [heq] at hx
  rw [hx]
  exact hC (s, y) ⟨hs, hy⟩

/-- A time reparametrization on the cover. -/
private noncomputable def pullTime (t a : ℝ) (z : ℝ × Cell d) :=
  (reflectedTime t a z.1, z.2)

private theorem continuous_pullTime (ha : a ∈ Ioo 0 t) :
    Continuous (pullTime (d := d) t a) :=
  ((continuous_reflectedTime ha).comp continuous_fst).prodMk continuous_snd

/-- Integrability of the reflected derivatives on the cover. -/
theorem ReferenceSlab.reflectedMoments (h : ReferenceSlab r P R t) (ha : a ∈ Ioo 0 t)
    (hA : 0 ≤ A)
    (hlp : ∀ s ∈ Icc 0 t, LpGrowth (torusVolume d) (fun x => ∑ k, |(P s).hess k x|) A)
    (hb : TimeGrowth R P t L B)
    (ha' : ∀ᵐ x ∂(volume : Measure (Cell d)), |R.dt a x| ≤ L * (∑ k, |(P a).hess k x|) + B) :
    HasLocalExpMoment (Function.uncurry (reflectEquation R t a).dt) ∧
      ∀ k, HasLocalExpMoment (fun z : ℝ × Cell d => (P (reflectedTime t a z.1)).hess k z.2) := by
  let H := fun z : ℝ × Cell d => ∑ k, |(P (reflectedTime t a z.1)).hess k z.2|
  have hm (k) : Measurable (fun z : ℝ × Cell d => (P (reflectedTime t a z.1)).hess k z.2) :=
    (h.hess k).comp (continuous_pullTime ha).measurable
  have hper (k) : SpacePeriodic (fun z : ℝ × Cell d => (P (reflectedTime t a z.1)).hess k z.2) := by
    intro b z
    simp only [Prod.fst_add, Prod.snd_add, add_zero]
    exact h.hess_periodic _ (reflectedTime_mem ha z.1) k b z.2
  have hM : Measurable H := Finset.measurable_sum _ fun k _ => continuous_abs.measurable.comp (hm k)
  have hmt : Measurable (Function.uncurry (reflectEquation R t a).dt) :=
    ((measurable_reflectedSign t a).comp measurable_fst).mul
      (h.time.comp (continuous_pullTime ha).measurable)
  refine derivativeMoments_of_growth (R := reflectEquation R t a) (P := P ∘ reflectedTime t a)
    (C := L) (B := B) hmt hm hper hA (ae_of_all _ fun s => hlp _ (reflectedTime_mem ha s)) ?_
  let F := Function.uncurry (reflectEquation R t a).dt
  have hmle : MeasurableSet {z | |F z| ≤ L * H z + B} :=
    measurableSet_le (continuous_abs.measurable.comp hmt)
      ((measurable_const.mul hM).add measurable_const)
  refine (Measure.ae_prod_iff_ae_ae (p := fun z => |F z| ≤ L * H z + B) hmle).mpr ?_
  have haux : ∀ᵐ s ∂volume, ∀ᵐ x ∂(volume : Measure (Cell d)),
      |R.dt (reflectedTime t a s) x| ≤ L * H (s, x) + B :=
    ae_reflectedTime (P := fun u => ∀ᵐ x ∂(volume : Measure (Cell d)),
      |R.dt u x| ≤ L * (∑ k, |(P u).hess k x|) + B) ha ha' hb
  filter_upwards [haux] with s hs
  filter_upwards [hs] with x hx
  change |reflectedSign t a s * R.dt (reflectedTime t a s) x| ≤ L * H (s, x) + B
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_reflectedSign_le t a s)).trans hx

/-- The extended time derivative is the original derivative on the slab. -/
theorem time_integrable_on_slab (ha : a ∈ Ioo 0 t)
    (h : HasLocalExpMoment (Function.uncurry (reflectEquation R t a).dt)) :
    LocallyIntegrable (Function.uncurry R.dt)
      ((volume.restrict (Icc 0 t)).prod volume) := by
  let μ := (volume.restrict (Icc 0 t)).prod (volume : Measure (Cell d))
  have hle : μ ≤ cellTimeVolume d := by
    dsimp [μ, cellTimeVolume]
    rw [Measure.restrict_prod_eq_prod_univ]
    exact Measure.restrict_le_self
  have hae : ∀ᵐ z ∂μ, z.1 ∈ Icc 0 t :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  rw [locallyIntegrable_iff]
  intro K hK
  refine (Integrable.mono_measure (h.locallyIntegrable.integrableOn_isCompact hK)
    (Measure.restrict_mono (Subset.refl K) hle)).congr ?_
  filter_upwards [ae_restrict_of_ae hae] with z hz
  exact congrFun (reflectEquation_eq (R := R) ha hz) z.2

/-- Assemble the weak partials on the entire cover from time sections
and almost-everywhere spatial partials on the slab. -/
theorem ReferenceSlab.reflectedDerivatives (h : ReferenceSlab r P R t) (ha : a ∈ Ioo 0 t)
    (hsp : SpatialDerivatives (r a) (P a))
    (hg : ∀ s ∈ Icc 0 t, ∀ j x, |(P s).grad j x| ≤ G)
    (hdt : LocallyIntegrable (Function.uncurry (reflectEquation R t a).dt) (cellTimeVolume d))
    (hH : ∀ k, LocallyIntegrable
      (fun z : ℝ × Cell d => (P (reflectedTime t a z.1)).hess k z.2) (cellTimeVolume d))
    (hpath : ∀ᵐ x ∂(volume : Measure (Cell d)), IntervalIntegrable (fun s => R.dt s x) volume 0 t ∧
      ∀ s ∈ Icc 0 t, r s x = r 0 x + ∫ u in (0 : ℝ)..s, R.dt u x) :
    PeriodicDerivatives (Function.uncurry (r ∘ reflectedTime t a))
      (Function.uncurry (reflectEquation R t a).dt)
      (fun j z => (P (reflectedTime t a z.1)).grad j z.2)
      (fun k z => (P (reflectedTime t a z.1)).hess k z.2) := by
  let g := fun j (z : ℝ × Cell d) => (P (reflectedTime t a z.1)).grad j z.2
  have hf : Continuous (Function.uncurry (r ∘ reflectedTime t a)) :=
    h.continuous.comp_continuous (continuous_pullTime ha)
      (fun z => ⟨reflectedTime_mem ha z.1, mem_univ _⟩)
  have hm (j) : Measurable (g j) := (h.grad j).comp (continuous_pullTime ha).measurable
  have hb (j z) : ‖g j z‖ ≤ G := hg _ (reflectedTime_mem ha z.1) j z.2
  have hgi (j) : LocallyIntegrable (g j) (cellTimeVolume d) := by
    have hi : LocallyIntegrable (fun _ : ℝ × Cell d => G) (cellTimeVolume d) :=
      continuous_const.locallyIntegrable
    exact hi.mono (hm j).aestronglyMeasurable
      (ae_of_all _ fun z => (hb j z).trans (Real.le_norm_self _))
  have hs := ae_reflectedTime ha hsp h.spatial
  refine ⟨hf, ?_, hdt, hgi, hH, ?_, ?_, ?_⟩
  · intro b z
    simp only [Function.uncurry, Function.comp_apply, Prod.fst_add, Prod.snd_add, add_zero]
    exact h.periodic _ (reflectedTime_mem ha z.1) b z.2
  · apply weakPartial_time_of_slices hf.locallyIntegrable hdt
    filter_upwards [hpath] with x hx
    exact reflectedTime_weak (f := fun s => r s x) ha hx.1 hx.2
  · intro j
    exact weakPartial_space_of_slices hf.locallyIntegrable (hgi j)
      (hs.mono fun _ hq => hq.1 j)
  · intro k
    exact weakPartial_space_of_slices (hgi (finProdFinEquiv.symm k).1)
      (hH k) (hs.mono fun _ hq => hq.2 k)

/-- Package the reflected partials with the stronger moment assumptions
used for weighted testing in Theorem 1. -/
theorem ReferenceSlab.reflected (h : ReferenceSlab r P R t) (ha : a ∈ Ioo 0 t)
    (hsp : SpatialDerivatives (r a) (P a))
    (hc : 0 < c) (hlo : ∀ s ∈ Icc 0 t, ∀ x, c ≤ r s x)
    (hg : ∀ s ∈ Icc 0 t, ∀ j x, |(P s).grad j x| ≤ G)
    (hdt : HasLocalExpMoment (Function.uncurry (reflectEquation R t a).dt))
    (hH : ∀ k, HasLocalExpMoment (fun z : ℝ × Cell d => (P (reflectedTime t a z.1)).hess k z.2))
    (hpath : ∀ᵐ x ∂(volume : Measure (Cell d)), IntervalIntegrable (fun s => R.dt s x) volume 0 t ∧
      ∀ s ∈ Icc 0 t, r s x = r 0 x + ∫ u in (0 : ℝ)..s, R.dt u x) :
    TorusReferenceMoments (r ∘ reflectedTime t a) (P ∘ reflectedTime t a) (reflectEquation R t a) := by
  obtain ⟨C, hC⟩ := h.bounded
  exact ⟨h.reflectedDerivatives ha hsp hg hdt.locallyIntegrable
      (fun k => (hH k).locallyIntegrable) hpath,
    ⟨c, hc, fun z => hlo _ (reflectedTime_mem ha z.1) z.2⟩,
    ⟨C, fun z => (Real.le_norm_self _).trans (hC _ (reflectedTime_mem ha z.1) z.2)⟩,
    ⟨G, fun j z => hg _ (reflectedTime_mem ha z.1) j z.2⟩,
    fun j => (h.grad j).comp (continuous_pullTime ha).measurable, hdt, hH⟩

end JabinWang
