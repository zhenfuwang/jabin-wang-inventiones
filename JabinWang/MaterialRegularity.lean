import JabinWang.MaterialEquation
import JabinWang.MaterialLog
import JabinWang.WeakReferenceExtension

/-!
# Reflection of the material derivative

The ordinary time derivative gives the weak chain rule on the cover.
The material derivative has exponential moments. Reflection preserves
the spatial envelope for their difference, including the frozen slices.
-/

namespace JabinWang
open MeasureTheory Set
open scoped RealInnerProductSpace

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {t c G A σ a : ℝ} {e : Fin d → E} {b : Cell d → ℝ}
  {r : ℝ → Cell d → ℝ} {P : ℝ → InteractionFields (Cell d) d}
  {R : ReferenceEquation (Cell d) E}

private theorem reflected_transport_bound (ha : a ∈ Ioo 0 t) (he : Orthonormal ℝ e)
    (hc : 0 < c) (hlo : ∀ s ∈ Icc 0 t, ∀ x, c ≤ r s x)
    (hg : ∀ s ∈ Icc 0 t, ∀ j x, |(P s).grad j x| ≤ G)
    (hb : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ x, ‖R.drift s x‖ ≤ b x)
    (hba : ∀ x, ‖R.drift a x‖ ≤ b x) :
    ∀ᵐ z ∂cellTimeVolume d,
      ‖(ParticleTest.logData (r ∘ reflectedTime t a) (P ∘ reflectedTime t a) e
        (reflectEquation R t a)).dt z -
        (reflectEquation (materialEquation P e R) t a).dt z.1 z.2 /
          r (reflectedTime t a z.1) z.2‖ ≤ (∑ _ : Fin d, b z.2 * G) / c := by
  have hd : ∀ᵐ z ∂cellTimeVolume d, ∀ x, ‖R.drift (reflectedTime t a z.1) x‖ ≤ b x :=
    Measure.quasiMeasurePreserving_fst.ae (ae_reflectedTime ha hba hb)
  filter_upwards [hd] with z hz
  let q := reflectedTime t a z.1
  have hq := reflectedTime_mem ha z.1
  have hr := hlo q hq z.2
  change ‖reflectedSign t a z.1 * R.dt q z.2 / r q z.2 -
    reflectedSign t a z.1 * (R.dt q z.2 +
      ∑ j, ⟪R.drift q z.2, e j⟫ * (P q).grad j z.2) / r q z.2‖ ≤ _
  rw [← sub_div, ← mul_sub, sub_add_cancel_left, norm_div, norm_mul, norm_neg,
    Real.norm_of_nonneg (hc.trans_le hr).le]
  refine (div_le_div_of_nonneg_left (by positivity) hc hr).trans
    (div_le_div_of_nonneg_right ?_ hc.le)
  refine (mul_le_of_le_one_left (norm_nonneg _) (abs_reflectedSign_le t a z.1)).trans
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hi := abs_real_inner_le_norm (R.drift q z.2) (e j)
  rw [he.norm_eq_one, mul_one] at hi
  exact mul_le_mul (hi.trans (hz z.2)) (hg q hq j z.2) (abs_nonneg _)
    ((norm_nonneg _).trans (hz z.2))

/-- Once the reflected derivative bounds have been obtained, the
extension and the logarithmic chain rule are independent of their form. -/
theorem ReferenceSlab.extendMaterial_at (h : ReferenceSlab r P R t) (ht : 0 < t)
    (he : Orthonormal ℝ e) (hc : 0 < c) (hlo : ∀ s ∈ Icc 0 t, ∀ x, c ≤ r s x)
    (hg : ∀ s ∈ Icc 0 t, ∀ j x, |(P s).grad j x| ≤ G)
    (htime : ReferenceTimeEquation r R.dt t)
    (hi : LocallyIntegrable (Function.uncurry R.dt) ((volume.restrict (Icc 0 t)).prod volume))
    (hb : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ x, ‖R.drift s x‖ ≤ b x)
    (ha : a ∈ Ioo 0 t) (hsp : SpatialDerivatives (r a) (P a))
    (hba : ∀ x, ‖R.drift a x‖ ≤ b x)
    (L : DerivativeClass d)
    (hp : L.holds (Function.uncurry (reflectEquation (materialEquation P e R) t a).dt))
    (hH : ∀ k, L.holds (fun z : ℝ × Cell d => (P (reflectedTime t a z.1)).hess k z.2)) :
    ∃ r' P', ∃ R' : ReferenceEquation (Cell d) E, ∃ p,
      MaterialLog r' P' e R' p (fun x => (∑ _ : Fin d, b x * G) / c) L ∧
      EqOn r' r (Icc 0 t) ∧ EqOn P' P (Icc 0 t) ∧ EqOn R'.dt R.dt (Icc 0 t) ∧
      R'.drift = R.drift := by
  have hpaths := (htime.balance ht h.continuous h.bounded hi).paths ht h.continuous h.bounded hi
  have hder := h.reflectedDerivatives ha hsp hg (locallyIntegrable_reflectedSign ha hi)
    (fun k => L.locallyIntegrable (hH k)) hpaths
  have hm : Measurable (fun z : ℝ × Cell d => (reflectedTime t a z.1, z.2)) :=
    ((continuous_reflectedTime ha).measurable.comp measurable_fst).prodMk measurable_snd
  have hlo' (z : ℝ × Cell d) : c ≤ r (reflectedTime t a z.1) z.2 :=
    hlo _ (reflectedTime_mem ha z.1) _
  obtain ⟨C, hC⟩ := h.bounded
  refine ⟨r ∘ reflectedTime t a, P ∘ reflectedTime t a, reflectEquation R t a,
    fun z => (reflectEquation (materialEquation P e R) t a).dt z.1 z.2 / r (reflectedTime t a z.1) z.2,
    ?_, fun s hs => congrArg r (reflectedTime_eq hs a),
    fun s hs => congrArg P (reflectedTime_eq hs a), reflectEquation_eq ha, rfl⟩
  exact materialLog_of_class L he hder hc hlo'
    (C := C) (fun z => (Real.le_norm_self _).trans (hC _ (reflectedTime_mem ha z.1) z.2))
    (B := G) (fun j z => hg _ (reflectedTime_mem ha z.1) j z.2)
    (fun j => (h.grad j).comp hm)
    (((measurable_reflectedSign t a).comp measurable_fst).mul (h.time.comp hm))
    hH (L.div hp hder.continuous.measurable hc hlo')
    (reflected_transport_bound ha he hc hlo hg hb hba)

/-- Extend the logarithmic test with separate estimates for the material
derivative and the first-order transport. -/
theorem ReferenceSlab.extendMaterial (h : ReferenceSlab r P R t) (ht : 0 < t)
    (he : Orthonormal ℝ e) (hc : 0 < c) (hlo : ∀ s ∈ Icc 0 t, ∀ x, c ≤ r s x)
    (hg : ∀ s ∈ Icc 0 t, ∀ j x, |(P s).grad j x| ≤ G)
    (hA : 0 ≤ A)
    (hlp : ∀ s ∈ Icc 0 t, LpGrowth (torusVolume d) (fun x => ∑ k, |(P s).hess k x|) A)
    (heq : SlabEquation r P (materialEquation P e R) e σ t)
    (htime : ReferenceTimeEquation r R.dt t)
    (hd : StronglyMeasurable (Function.uncurry R.drift))
    (hi : LocallyIntegrable (Function.uncurry R.dt) ((volume.restrict (Icc 0 t)).prod volume))
    (hb : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ x, ‖R.drift s x‖ ≤ b x) :
    ∃ r' P', ∃ R' : ReferenceEquation (Cell d) E, ∃ p,
      MaterialLog r' P' e R' p (fun x => (∑ _ : Fin d, b x * G) / c) ∧
      EqOn r' r (Icc 0 t) ∧ EqOn P' P (Icc 0 t) ∧ EqOn R'.dt R.dt (Icc 0 t) ∧
      R'.drift = R.drift := by
  obtain ⟨B, hB⟩ := heq.timeGrowth
  obtain ⟨a, hgood, ha⟩ := (Measure.dense_of_ae
    (ae_imp_of_ae_restrict ((h.spatial.and hB).and hb))).exists_mem_open isOpen_Ioo
      (nonempty_Ioo.mpr ht)
  obtain ⟨⟨hsp, ha'⟩, hba⟩ := hgood (Ioo_subset_Icc_self ha)
  have hs : ReferenceSlab r P (materialEquation P e R) t :=
    { h with time := materialEquation_time_measurable h.time hd h.grad }
  obtain ⟨hp, hH⟩ := hs.reflectedMoments ha hA hlp hB ha'
  exact h.extendMaterial_at ht he hc hlo hg htime hi hb ha hsp hba (exponentialClass d) hp hH

end JabinWang
