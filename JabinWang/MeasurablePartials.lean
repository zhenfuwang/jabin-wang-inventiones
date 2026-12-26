import JabinWang.ReferenceSlab

/-!
# Jointly measurable versions of spatial weak derivatives

A weak derivative can be specified separately on each time slice. Differentiate
the spatial mollifications by moving the derivative onto the bump. Their
pointwise limsup is jointly measurable and realizes the given derivative
almost everywhere on each admissible slice.
-/

namespace JabinWang
open MeasureTheory Filter
open scoped ContDiff

variable {d : ℕ} {f g f' g' : Cell d → ℝ} {v : Cell d}

/-- Changes on spatial null sets preserve the distributional identity. -/
theorem WeakPartial.congr (h : WeakPartial volume f g v)
    (hf : f' =ᵐ[volume] f) (hg : g' =ᵐ[volume] g) : WeakPartial volume f' g' v := by
  intro ψ hψ hc
  exact (integral_congr_ae (hf.mul (ae_eq_refl (fun x => fderiv ℝ ψ x v)))).trans
    ((h ψ hψ hc).trans (congrArg Neg.neg (integral_congr_ae (hg.symm.mul (ae_eq_refl ψ)))))

/-- A measurable spatial derivative at positive scale. -/
noncomputable def partialAverage (F : ℝ → Cell d → ℝ) (v : Cell d) (n : ℕ)
    (s : ℝ) (x : Cell d) : ℝ :=
  ∫ y, F s y * fderiv ℝ ((smallBump (Cell d) n).normed volume) (x - y) v

variable {F : ℝ → Cell d → ℝ} {s : ℝ}

theorem partialAverage_measurable (hF : Measurable (Function.uncurry F))
    (v : Cell d) (n : ℕ) : Measurable (Function.uncurry (partialAverage F v n)) := by
  let φ := (smallBump (Cell d) n).normed volume
  have hd : ContDiff ℝ ∞ φ := ContDiffBump.contDiff_normed _
  have hc : Continuous (fun z : (ℝ × Cell d) × Cell d =>
      fderiv ℝ φ (z.1.2 - z.2) v) :=
    ((hd.continuous_fderiv (by simp)).comp
      ((continuous_snd.comp continuous_fst).sub continuous_snd)).clm_apply continuous_const
  have hm : Measurable (fun z : (ℝ × Cell d) × Cell d => F z.1.1 z.2) :=
    hF.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  exact (hm.mul hc.measurable).stronglyMeasurable.integral_prod_right'.measurable

/-- This choice only depends on the undifferentiated field. -/
noncomputable def partialVersion (F : ℝ → Cell d → ℝ) (v : Cell d)
    (s : ℝ) (x : Cell d) : ℝ :=
  limsup (fun n => partialAverage F v n s x) atTop

theorem partialVersion_measurable (hF : Measurable (Function.uncurry F)) (v : Cell d) :
    Measurable (Function.uncurry (partialVersion F v)) :=
  Measurable.limsup (partialAverage_measurable hF v)

private theorem partialAverage_eq (h : WeakPartial volume (F s) g v)
    (hf : LocallyIntegrable (F s) volume) (n : ℕ) (x : Cell d) :
    partialAverage F v n s x = smoothSeq volume g n x :=
  (fderiv_mollify _ hf x v).symm.trans (h.smoothSeq hf n x)

/-- No exceptional set of times is introduced by selecting the version. -/
theorem WeakPartial.partialVersion_eq (h : WeakPartial volume (F s) g v)
    (hf : LocallyIntegrable (F s) volume) (hg : LocallyIntegrable g volume) :
    partialVersion F v s =ᵐ[volume] g := by
  filter_upwards [smoothSeq_ae hg] with x hx
  unfold partialVersion
  simp_rw [partialAverage_eq h hf]
  exact hx.limsup_eq

theorem WeakPartial.partialVersion_periodic (h : WeakPartial volume (F s) g v)
    (hf : LocallyIntegrable (F s) volume) {b : Cell d} (hp : Function.Periodic g b) :
    Function.Periodic (partialVersion F v s) b := by
  intro x
  unfold partialVersion
  simp_rw [partialAverage_eq h hf, fun n => smoothSeq_periodic (μ := volume) hp n x]

end JabinWang
