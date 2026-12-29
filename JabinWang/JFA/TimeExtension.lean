import JabinWang.JFA.Regularization

/-!
# Spatial weak derivatives of a zero extension in time
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ContDiff RealInnerProductSpace
noncomputable section

variable {Y E : Type*} [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ] {T : ℝ}

/-- Extension by zero from the closed time interval. -/
def timeZero [Zero E] (T : ℝ) (g : ℝ × Y → E) (w : ℝ × Y) :=
  if w.1 ∈ Icc 0 T then g w else 0

omit [MeasurableSpace Y] in
theorem timeZero_eq [Zero E] (g : ℝ × Y → E) {w : ℝ × Y} (hw : w.1 ∈ Icc 0 T) :
    timeZero T g w = g w := if_pos hw

theorem timeZero_measurable [MeasurableSpace E] [Zero E] {g : ℝ × Y → E}
    (hg : Measurable g) (T : ℝ) : Measurable (timeZero T g) :=
  Measurable.ite (measurable_fst measurableSet_Icc) hg measurable_const

theorem timeZero_ae [Zero E] {g : ℝ × Y → E} {P : ℝ × Y → E → Prop}
    (hg : ∀ᵐ w ∂cylinder μ T, P w (g w)) (hz : ∀ w, P w 0) :
    ∀ᵐ w ∂(volume : Measure ℝ).prod μ, P w (timeZero T g w) := by
  rw [cylinder_eq, ae_restrict_iff' (measurableSet_Icc.prod MeasurableSet.univ)] at hg
  filter_upwards [hg] with w hw
  unfold timeZero
  split_ifs with h
  · exact hw ⟨h,mem_univ _⟩
  · exact hz _

theorem timeZero_bound [NormedAddCommGroup E] {g : ℝ × Y → E} {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ᵐ w ∂cylinder μ T, ‖g w‖ ≤ B) :
    ∀ᵐ w ∂(volume : Measure ℝ).prod μ, ‖timeZero T g w‖ ≤ B :=
  timeZero_ae (P := fun _ x => ‖x‖ ≤ B) hg (fun _ => by simpa)

theorem integral_timeZero (μ : Measure Y) [SigmaFinite μ] (T : ℝ) (g : ℝ × Y → ℝ) :
    (∫ w, timeZero T g w ∂(volume : Measure ℝ).prod μ) = ∫ w, g w ∂cylinder μ T := by
  rw [cylinder_eq, ← integral_indicator (measurableSet_Icc.prod MeasurableSet.univ)]
  exact integral_congr_ae (ae_of_all _ fun w => by simp [timeZero,indicator])

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [BorelSpace Y] [FiniteDimensional ℝ Y]
  {f g : ℝ × Y → ℝ} {v : Y}

omit [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y] in
/-- The spatial directional derivative in a joint test agrees with the
directional derivative in the fixed-time slice. -/
theorem slice_derivative {ψ : ℝ × Y → ℝ} (hψ : ContDiff ℝ ∞ ψ) (s : ℝ) (z v : Y) :
    fderiv ℝ (fun y => ψ (s,y)) z v = fderiv ℝ ψ (s,z) (0,v) := by
  have h := ((hψ.differentiable (by simp) (s,z)).hasFDerivAt.comp z
    (hasFDerivAt_prodMk_right s z)).fderiv
  exact congrArg (fun L : Y →L[ℝ] ℝ => L v) h

omit [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y] [NormedSpace ℝ Y] in
theorem slice_compact {ψ : ℝ × Y → ℝ} (hψ : HasCompactSupport ψ) (s : ℝ) :
    HasCompactSupport (fun z => ψ (s,z)) := by
  apply HasCompactSupport.of_support_subset_isCompact (hψ.isCompact.image continuous_snd)
  exact fun z hz => ⟨(s,z),subset_tsupport ψ hz,rfl⟩

omit [FiniteDimensional ℝ Y] in
theorem spatial_partial (hf : LocallyIntegrable f ((volume : Measure ℝ).prod μ))
    (hg : LocallyIntegrable g ((volume : Measure ℝ).prod μ))
    (hw : ∀ᵐ s ∂volume, WeakPartial μ (fun z => f (s,z)) (fun z => g (s,z)) v) :
    WeakPartial ((volume : Measure ℝ).prod μ) f g (0,v) := by
  intro ψ hψ hs
  have hd := (hψ.continuous_fderiv (by simp)).clm_apply (continuous_const (y := (0,v)))
  have hi : Integrable (fun w => f w * fderiv ℝ ψ w (0,v)) ((volume : Measure ℝ).prod μ) :=
    hf.integrable_smul_right_of_hasCompactSupport hd (hs.fderiv_apply ℝ _)
  have hj : Integrable (fun w => g w * ψ w) ((volume : Measure ℝ).prod μ) :=
    hg.integrable_smul_right_of_hasCompactSupport hψ.continuous hs
  rw [integral_prod _ hi,integral_prod _ hj,← integral_neg]
  apply integral_congr_ae
  filter_upwards [hw] with s hs'
  have hh := hs' (fun z => ψ (s,z))
    (hψ.comp (contDiff_const.prodMk contDiff_id)) (slice_compact hs s)
  simp_rw [slice_derivative hψ] at hh
  exact hh

omit [FiniteDimensional ℝ Y] in
theorem timeZero_partial
    (hf : LocallyIntegrable (timeZero T f) ((volume : Measure ℝ).prod μ))
    (hg : LocallyIntegrable (timeZero T g) ((volume : Measure ℝ).prod μ))
    (hw : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      WeakPartial μ (fun z => f (s,z)) (fun z => g (s,z)) v) :
    WeakPartial ((volume : Measure ℝ).prod μ) (timeZero T f) (timeZero T g) (0,v) := by
  refine spatial_partial hf hg ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hw] with s hs
  by_cases h : s ∈ Icc 0 T
  · simpa only [timeZero,h,if_true] using hs h
  · intro ψ _ _
    simp [timeZero,h]

end
end JabinWang.JFA
