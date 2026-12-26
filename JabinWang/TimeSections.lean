import JabinWang.TorusMeasure
import JabinWang.WeakTimeBalance

/-!
# Time sections of the reference equation

Spatial test pairings convert the weak balance to an endpoint identity at
every time by continuity. At each fixed time the fundamental lemma gives
equality almost everywhere in space. A countable dense set of times then
gives one exceptional set valid for the whole closed interval.
-/

namespace JabinWang
open MeasureTheory Set Filter TopologicalSpace
open scoped ContDiff

variable {d : ℕ}

/-- The reference density satisfies the weak time balance after testing
against any smooth compactly supported function on the spatial cover. -/
def ReferenceTimeBalance (f g : ℝ → Cell d → ℝ) (T : ℝ) : Prop :=
  ∀ ψ : Cell d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    WeakTimeBalance (fun s => ∫ x, f s x * ψ x)
      (fun s => ∫ x, (∫ u in (0 : ℝ)..s, g u x) * ψ x) T

namespace ReferenceTimeBalance

variable {f g : ℝ → Cell d → ℝ} {T s : ℝ} {ψ : Cell d → ℝ}

/-- On a compact spatial set the source is integrable up to either time trace. -/
private theorem source_box
    (hg : LocallyIntegrable (Function.uncurry g) ((volume.restrict (Icc 0 T)).prod volume))
    (hs : s ∈ Icc 0 T) {K : Set (Cell d)} (hK : IsCompact K) :
    Integrable (Function.uncurry g) ((volume.restrict (Ioc 0 s)).prod (volume.restrict K)) := by
  have hi := hg.integrableOn_isCompact
    ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod hK)
  rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_restrict_of_subset
    (Subset.refl _), Measure.prod_restrict] at hi
  rw [Measure.prod_restrict]
  exact hi.mono_measure (Measure.restrict_mono
    (prod_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)) (Subset.refl _)) le_rfl)

private theorem source_paths (ht : 0 ≤ T)
    (hg : LocallyIntegrable (Function.uncurry g) ((volume.restrict (Icc 0 T)).prod volume)) :
    ∀ᵐ x ∂(volume : Measure (Cell d)), IntervalIntegrable (fun s => g s x) volume 0 T := by
  have hi (n : ℕ) : ∀ᵐ x ∂(volume : Measure (Cell d)), x ∈ Metric.closedBall 0 n →
      IntervalIntegrable (fun s => g s x) volume 0 T := by
    rw [← ae_restrict_iff' measurableSet_closedBall]
    filter_upwards [(source_box hg (right_mem_Icc.mpr ht)
      (isCompact_closedBall 0 (n : ℝ))).prod_left_ae] with x hx
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hx
  filter_upwards [ae_all_iff.mpr hi] with x hx
  obtain ⟨n, hn⟩ := mem_iUnion.mp ((Metric.iUnion_closedBall_nat (0 : Cell d)).symm ▸
    (mem_univ x) : x ∈ ⋃ n : ℕ, Metric.closedBall (0 : Cell d) n)
  exact hx n hn

private theorem primitive_locallyIntegrable
    (hg : LocallyIntegrable (Function.uncurry g) ((volume.restrict (Icc 0 T)).prod volume))
    (hs : s ∈ Icc 0 T) :
    LocallyIntegrable (fun x => ∫ u in (0 : ℝ)..s, g u x) volume := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  simp_rw [intervalIntegral.integral_of_le hs.1]
  exact (source_box hg hs hK).integral_prod_right

/-- Fubini identifies the pairing of the primitive with the primitive of
the paired source on every subinterval starting at zero. -/
theorem source_pairing (ht : 0 ≤ T)
    (hg : LocallyIntegrable (Function.uncurry g) ((volume.restrict (Icc 0 T)).prod volume))
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    IntervalIntegrable (fun u => ∫ x, g u x * ψ x) volume 0 T ∧
    ∀ s ∈ Icc 0 T, (∫ x, (∫ u in (0 : ℝ)..s, g u x) * ψ x) =
      ∫ u in (0 : ℝ)..s, (∫ x, g u x * ψ x) := by
  let ν := (volume : Measure (Cell d)).restrict (tsupport ψ)
  let w := fun u x => ψ x * g u x
  have hi (s) (hs : s ∈ Icc 0 T) :
      Integrable (Function.uncurry w) ((volume.restrict (Ioc 0 s)).prod ν) :=
    (source_box hg hs hc).bdd_mul (hψ.comp continuous_snd).aestronglyMeasurable
      (by
        obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hψ
        exact ⟨C, fun z => hC z.2⟩)
  have hpair (p : Cell d → ℝ) : (∫ x, p x * ψ x) = ∫ x, ψ x * p x ∂ν := by
    trans ∫ x, p x * ψ x ∂ν
    · symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hzero : ψ x = 0 := not_ne_iff.mp fun h =>
        hx (subset_tsupport ψ (Function.mem_support.mpr h))
      exact mul_eq_zero_of_right _ hzero
    · exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  have he (u : ℝ) : (∫ x, g u x * ψ x) = ∫ x, w u x ∂ν := hpair (g u)
  simp_rw [he]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
    (hi T (right_mem_Icc.mpr ht)).integral_prod_left, fun s hs => ?_⟩
  rw [hpair (fun x => ∫ u in (0 : ℝ)..s, g u x)]
  simp_rw [intervalIntegral.integral_of_le hs.1]
  rw [integral_integral_swap (hi s hs)]
  exact integral_congr_ae (ae_of_all _ fun x => (integral_const_mul _ _).symm)

private theorem primitive_pairing (ht : 0 ≤ T)
    (hg : LocallyIntegrable (Function.uncurry g) ((volume.restrict (Icc 0 T)).prod volume))
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    ContinuousOn (fun s => ∫ x, (∫ u in (0 : ℝ)..s, g u x) * ψ x) (Icc 0 T) := by
  obtain ⟨hw, he⟩ := source_pairing ht hg hψ hc
  have hp := intervalIntegral.continuousOn_primitive_interval' hw left_mem_uIcc
  rw [uIcc_of_le ht] at hp
  exact hp.congr fun s hs => he s hs

private theorem continuous_space
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ Set.univ))
    (hs : s ∈ Icc 0 T) : Continuous (f s) :=
  hf.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hs, trivial⟩)

private theorem continuous_time
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ Set.univ))
    (x : Cell d) : ContinuousOn (fun s => f s x) (Icc 0 T) :=
  hf.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hs => ⟨hs, trivial⟩)

/-- A bounded continuous reference has continuous spatial pairings. -/
theorem density_pairing
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ Set.univ))
    (hb : ∃ C, ∀ s ∈ Icc 0 T, ∀ x, ‖f s x‖ ≤ C)
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    ContinuousOn (fun s => ∫ x, f s x * ψ x) (Icc 0 T) := by
  obtain ⟨C, hC⟩ := hb
  refine continuousOn_of_dominated (bound := fun x => C * ‖ψ x‖)
    (fun s hs => ((continuous_space hf hs).mul hψ).aestronglyMeasurable)
    (fun s hs => ae_of_all _ fun x => ?_)
    ((hψ.integrable_of_hasCompactSupport hc).norm.const_mul C)
    (ae_of_all _ fun x => (continuous_time hf x).mul continuousOn_const)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC _ hs _) (norm_nonneg _)

/-- For each fixed time the paired identity identifies both functions
almost everywhere in space. -/
theorem section_eq (h : ReferenceTimeBalance f g T) (ht : 0 < T)
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ Set.univ))
    (hb : ∃ C, ∀ s ∈ Icc 0 T, ∀ x, ‖f s x‖ ≤ C)
    (hg : LocallyIntegrable (Function.uncurry g) ((volume.restrict (Icc 0 T)).prod volume))
    (hs : s ∈ Icc 0 T) :
    ∀ᵐ x ∂(volume : Measure (Cell d)), f s x - f 0 x = ∫ u in (0 : ℝ)..s, g u x := by
  have hf₀ := continuous_space hf (left_mem_Icc.mpr ht.le)
  have hfs := continuous_space hf hs
  apply ae_eq_of_integral_contDiff_smul_eq (hfs.sub hf₀).locallyIntegrable
    (primitive_locallyIntegrable hg hs)
  intro ψ hψ hc
  have hpair := density_pairing hf hb hψ.continuous hc
  have he := Measure.eqOn_Icc_of_ae_eq volume ht.ne ((h ψ hψ hc).endpoints ht.le)
    (hpair.sub continuousOn_const) (primitive_pairing ht.le hg hψ.continuous hc) hs
  have hi : Integrable (fun x => f s x * ψ x) volume :=
    (hfs.mul hψ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have hi₀ : Integrable (fun x => f 0 x * ψ x) volume :=
    (hf₀.mul hψ.continuous).integrable_of_hasCompactSupport hc.mul_left
  rw [← integral_sub hi hi₀] at he
  simpa only [Pi.sub_apply, smul_eq_mul, sub_mul, mul_sub, mul_comm] using he

/-- One full-measure set of spatial points supports the time-primitive
identity at every time, including both endpoints. -/
theorem paths (h : ReferenceTimeBalance f g T) (ht : 0 < T)
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ Set.univ))
    (hb : ∃ C, ∀ s ∈ Icc 0 T, ∀ x, ‖f s x‖ ≤ C)
    (hg : LocallyIntegrable (Function.uncurry g) ((volume.restrict (Icc 0 T)).prod volume)) :
    ∀ᵐ x ∂(volume : Measure (Cell d)), IntervalIntegrable (fun s => g s x) volume 0 T ∧
      ∀ s ∈ Icc 0 T, f s x = f 0 x + ∫ u in (0 : ℝ)..s, g u x := by
  haveI : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, left_mem_Icc.mpr ht.le⟩⟩
  obtain ⟨q, hq⟩ := exists_dense_seq (Icc (0 : ℝ) T)
  filter_upwards [source_paths ht.le hg,
    ae_all_iff.mpr (fun n => h.section_eq ht hf hb hg (q n).property)] with x hx he
  have hp := intervalIntegral.continuousOn_primitive_interval' hx left_mem_uIcc
  rw [uIcc_of_le ht.le] at hp
  have heq := hq.equalizer ((continuous_time hf x).sub
    (continuousOn_const (c := f 0 x))).restrict hp.restrict (funext he)
  refine ⟨hx, fun s hs => ?_⟩
  exact sub_eq_iff_eq_add'.mp (congrFun heq ⟨s, hs⟩)

end ReferenceTimeBalance
end JabinWang
