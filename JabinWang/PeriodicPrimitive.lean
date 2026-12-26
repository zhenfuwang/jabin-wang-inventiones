import JabinWang.PeriodicCalculus

/-!
# A bounded right inverse of the periodic divergence

Average the vectors `y u(x - t y)` over the unit cell and `0 ≤ t ≤ 1`.
The divergence pairing against a smooth periodic test is evaluated by
translation and the fundamental theorem of calculus along line segments.
This construction only requires a measurable bounded input of mean zero.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ContDiff

variable {d : ℕ} {u φ : Cell d → ℝ} {B : ℝ}

namespace PeriodicPrimitive

private noncomputable def paths (d : ℕ) : Measure (Cell d × ℝ) :=
  (torusVolume d).prod (volume.restrict (Ioc 0 1))

private instance (d : ℕ) : IsProbabilityMeasure (paths d) := by
  haveI : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Ioc 0 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; simp⟩
  unfold paths
  infer_instance

private theorem path_bound (j : Fin d) : ∀ᵐ z ∂paths d, ‖z.1 j‖ ≤ 1 := by
  have hy : ∀ᵐ y ∂torusVolume d, ‖y j‖ ≤ 1 := by
    unfold torusVolume
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico)] with y hy
    rw [Real.norm_of_nonneg (hy j trivial).1]
    exact (hy j trivial).2.le
  exact Measure.quasiMeasurePreserving_fst.ae hy

private noncomputable def entry (u : Cell d → ℝ) (j : Fin d)
    (x : Cell d) (z : Cell d × ℝ) : ℝ :=
  z.1 j * u (x - z.2 • z.1)

private theorem entry_measurable (hm : Measurable u) (j : Fin d) :
    Measurable (Function.uncurry (entry u j)) :=
  ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)).mul
    (hm.comp (measurable_fst.sub ((measurable_snd.comp measurable_snd).smul
      (measurable_fst.comp measurable_snd))))

/-- Component j is the average of the j-th components of the path vectors. -/
noncomputable def potential (u : Cell d → ℝ) (j : Fin d) (x : Cell d) : ℝ :=
  ∫ z, entry u j x z ∂paths d

theorem measurable (hm : Measurable u) (j : Fin d) : Measurable (potential u j) :=
  (entry_measurable hm j).stronglyMeasurable.integral_prod_right.measurable

theorem periodic (hp : ∀ b : Fin d → ℤ, Function.Periodic u (fun j => (b j : ℝ)))
    (j : Fin d) (b : Fin d → ℤ) :
    Function.Periodic (potential u j) (fun i => (b i : ℝ)) := by
  intro x
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  unfold entry
  rw [add_sub_right_comm, hp b]

private theorem entry_bound (hb : ∀ x, |u x| ≤ B) (j : Fin d) (x : Cell d)
    (z : Cell d × ℝ) (hz : ‖z.1 j‖ ≤ 1) : ‖entry u j x z‖ ≤ B := by
  rw [entry, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans (hb _)

theorem bound (hb : ∀ x, |u x| ≤ B) (j : Fin d) (x : Cell d) :
    |potential u j x| ≤ B := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const B)
    ((path_bound j).mono fun z hz => entry_bound hb j x z hz)).trans_eq ?_
  rw [integral_const, measureReal_univ_eq_one, one_smul]

/-- The line integral of the directional derivative is the endpoint difference. -/
theorem line_identity (h : PeriodicTest φ) (x y : Cell d) :
    (∫ t in Ioc (0 : ℝ) 1, ∑ j, y j * cellPartial j φ (x + t • y)) =
      φ (x + y) - φ x := by
  let F := fun t : ℝ => ∑ j, y j * cellPartial j φ (x + t • y)
  have hF : Continuous F := continuous_finset_sum _ fun j _ =>
    continuous_const.mul ((h.partial j).1.continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const)))
  have hd (t : ℝ) : HasDerivAt (fun a : ℝ => φ (x + a • y)) (F t) t := by
    have hl : HasDerivAt (fun a : ℝ => x + a • y) y t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const y).const_add x
    have he : fderiv ℝ φ (x + t • y) y = F t := by
      have hy : ∑ j : Fin d, y j • (Pi.single j 1 : Cell d) = y := by
        ext i
        simp [Finset.sum_apply, Pi.single_apply]
      calc
        _ = fderiv ℝ φ (x + t • y) (∑ j : Fin d, y j • (Pi.single j 1 : Cell d)) :=
          congrArg _ hy.symm
        _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, F, cellPartial]
    rw [← he]
    exact (h.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hl
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => hd a)
    (hF.intervalIntegrable (μ := volume) 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one] at hh
  simpa only [one_smul, zero_smul, add_zero] using hh

private noncomputable def action (g : Cell d → ℝ) (j : Fin d)
    (x : Cell d) (z : Cell d × ℝ) : ℝ :=
  z.1 j * g (x + z.2 • z.1)

private theorem action_measurable {g : Cell d → ℝ} (h : PeriodicTest g) (j : Fin d) :
    Measurable (Function.uncurry (action g j)) :=
  ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)).mul
    (h.1.continuous.measurable.comp (measurable_fst.add ((measurable_snd.comp measurable_snd).smul
      (measurable_fst.comp measurable_snd))))

private theorem action_integrable {g : Cell d → ℝ} (h : PeriodicTest g)
    (j : Fin d) (x : Cell d) : Integrable (action g j x) (paths d) := by
  obtain ⟨C, hc⟩ := h.bounded
  refine Integrable.of_bound (action_measurable h j).of_uncurry_left.aestronglyMeasurable C ?_
  filter_upwards [path_bound j] with z hz
  rw [action, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans (hc _)

/-- Translate the test along the path instead of translating the density.
All three integration variables range over probability spaces. -/
private theorem duality (hB : 0 ≤ B) (hm : Measurable u)
    (hp : ∀ b : Fin d → ℤ, Function.Periodic u (fun j => (b j : ℝ)))
    (hb : ∀ x, |u x| ≤ B) {g : Cell d → ℝ} (h : PeriodicTest g) (j : Fin d) :
    Integrable (fun x => u x * ∫ z, action g j x z ∂paths d) (torusVolume d) ∧
    (∫ x, potential u j x * g x ∂torusVolume d) =
      ∫ x, u x * (∫ z, action g j x z ∂paths d) ∂torusVolume d := by
  let f := fun x z => entry u j x z * g x
  let F := fun x z => u x * action g j x z
  obtain ⟨C, hc⟩ := h.bounded
  have hi : Integrable (Function.uncurry f) ((torusVolume d).prod (paths d)) := by
    have hfm : Measurable (Function.uncurry f) :=
      (entry_measurable hm j).mul (h.1.continuous.measurable.comp measurable_fst)
    refine Integrable.of_bound hfm.aestronglyMeasurable (B * C) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (path_bound j)] with w hw
    change ‖entry u j w.1 w.2 * g w.1‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (entry_bound hb j _ _ hw) (hc _) (norm_nonneg _) hB
  have hI : Integrable (Function.uncurry F) ((torusVolume d).prod (paths d)) := by
    have hFm : Measurable (Function.uncurry F) :=
      (hm.comp measurable_fst).mul (action_measurable h j)
    refine Integrable.of_bound hFm.aestronglyMeasurable (B * C) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (path_bound j)] with w hw
    change ‖u w.1 * (w.2.1 j * g (w.1 + w.2.2 • w.2.1))‖ ≤ _
    rw [norm_mul, norm_mul]
    exact mul_le_mul (hb _) ((mul_le_of_le_one_left (norm_nonneg _) hw).trans (hc _))
      (by positivity) hB
  have he (z : Cell d × ℝ) : (∫ x, f x z ∂torusVolume d) = ∫ x, F x z ∂torusVolume d := by
    have hper (b : Fin d → ℤ) : Function.Periodic (fun x => f x z) (fun j => (b j : ℝ)) := by
      intro x
      dsimp only [f, entry]
      rw [add_sub_right_comm, hp b, h.2 b]
    rw [← integral_cell_shift hper (z.2 • z.1)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [f, F, entry, action, add_sub_cancel_right, mul_left_comm, mul_comm]
  constructor
  · simpa only [F, Function.uncurry_apply_pair, integral_const_mul] using hI.integral_prod_left
  · simp_rw [potential, ← integral_mul_const, ← integral_const_mul]
    rw [integral_integral_swap hi, integral_integral_swap hI]
    exact integral_congr_ae (ae_of_all _ he)

private theorem action_sum (h : PeriodicTest φ) (x : Cell d) :
    (∑ j, ∫ z, action (cellPartial j φ) j x z ∂paths d) =
      (∫ y, φ y ∂torusVolume d) - φ x := by
  have hi (j) (_ : j ∈ Finset.univ) := action_integrable (h.partial j) j x
  rw [← integral_finset_sum Finset.univ hi, paths, integral_prod _ (integrable_finset_sum _ hi)]
  have hshift : (∫ y, φ (x + y) ∂torusVolume d) = ∫ y, φ y ∂torusVolume d := by
    simp_rw [add_comm x]
    exact integral_cell_shift h.2 x
  have hiφ : Integrable (fun y => φ (x + y)) (torusVolume d) := by
    simp_rw [add_comm x]
    exact (h.shift x).integrable
  trans ∫ y, φ (x + y) - φ x ∂torusVolume d
  · exact integral_congr_ae (ae_of_all _ fun y => line_identity h x y)
  · rw [integral_sub hiφ (integrable_const _), hshift, integral_const, measureReal_univ_eq_one,
      one_smul]

theorem by_parts (hB : 0 ≤ B) (hm : Measurable u)
    (hp : ∀ b : Fin d → ℤ, Function.Periodic u (fun j => (b j : ℝ)))
    (hb : ∀ x, |u x| ≤ B) (hz : (∫ x, u x ∂torusVolume d) = 0) (h : PeriodicTest φ) :
    (∫ x, u x * φ x ∂torusVolume d) =
      -(∑ j, ∫ x, potential u j x * cellPartial j φ x ∂torusVolume d) := by
  have hd (j : Fin d) := duality hB hm hp hb (h.partial j) j
  have hu : Integrable u (torusVolume d) :=
    Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all _ fun x => hb x)
  obtain ⟨C, hc⟩ := h.bounded
  have hi : Integrable (fun x => u x * φ x) (torusVolume d) := by
    refine Integrable.of_bound (hm.mul h.1.continuous.measurable).aestronglyMeasurable
      (B * C) (ae_of_all _ fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul (hb x) (hc x) (norm_nonneg _) hB
  simp_rw [fun j => (hd j).2]
  rw [← integral_finset_sum Finset.univ (fun j _ => (hd j).1)]
  simp_rw [← Finset.mul_sum, action_sum h, mul_sub]
  rw [integral_sub (hu.mul_const _) hi, integral_mul_const, hz, zero_mul, zero_sub, neg_neg]

end PeriodicPrimitive

/-- A zero-mean periodic field is a weak divergence, with no increase in
the uniform bound for each component of the primitive. -/
theorem exists_periodic_primitive (hB : 0 ≤ B) (hm : Measurable u)
    (hp : ∀ b : Fin d → ℤ, Function.Periodic u (fun j => (b j : ℝ)))
    (hb : ∀ x, |u x| ≤ B) (hz : (∫ x, u x ∂torusVolume d) = 0) :
    ∃ V : Fin d → Cell d → ℝ, (∀ j, Measurable (V j)) ∧
      (∀ j, ∀ b : Fin d → ℤ, Function.Periodic (V j) (fun i => (b i : ℝ))) ∧
      (∀ j x, |V j x| ≤ B) ∧ ∀ φ, PeriodicTest φ →
        (∫ x, u x * φ x ∂torusVolume d) =
          -(∑ j, ∫ x, V j x * cellPartial j φ x ∂torusVolume d) :=
  ⟨PeriodicPrimitive.potential u, PeriodicPrimitive.measurable hm,
    PeriodicPrimitive.periodic hp, PeriodicPrimitive.bound hb,
    fun _ => PeriodicPrimitive.by_parts hB hm hp hb hz⟩

end JabinWang
