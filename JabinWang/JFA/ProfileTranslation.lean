import JabinWang.JFA.SegmentIntegral
import JabinWang.JFA.ProfileGeometry

/-!
# Translation estimates on phase space and on a periodic cell

Rademacher's theorem is used on the covering space. Translation of
the gradient norm preserves the integral over one period.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {N d : ℕ} {M τ T L A k h δ θ : ℝ} {K : V → V → V}
    {p f g : Phase V → ℝ} {q : ℝ → Phase V → ℝ} {W : Phase V → Phase V}
    {e : OrthonormalBasis (Fin d) ℝ V} {dx dv : Measure V} {μ : Measure (Phase V)}

variable [SigmaFinite dx] [SigmaFinite dv] {D : Translations dx}

omit [InnerProductSpace ℝ V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem Stable.translate_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {F : Phase V → E}
    (hs : Stable D F) (hf : Measurable F) (a : V) :
    (∫ z, F (z+(a,0)) ∂dx.prod dv) = ∫ z, F z ∂dx.prod dv := by
  have ht := (D.preserve a).prod (MeasurePreserving.id dv)
  have he := integral_map (μ := dx.prod dv) ht.measurable.aemeasurable hf.aestronglyMeasurable
  rw [ht.map_eq] at he
  refine Eq.trans ?_ he.symm
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  refine (hs.reduce (z+(a,0))).symm.trans (congrArg F ?_)
  exact Prod.ext rfl (add_zero _)

theorem Stable.translate_density (hs : Stable D p) (hp : Density (dx.prod dv) p) (a : V) :
    Density (dx.prod dv) (fun z => p (z+(a,0))) :=
  ⟨hp.measurable.comp (measurable_id.add_const _),fun _ => hp.nonneg _,
    (hs.translate_integral hp.measurable a).trans hp.mass⟩

theorem Stable.translate_gradient (hs : Stable D p)
    (hi : Integrable (fun z => ‖_root_.fderiv ℝ p z‖) (dx.prod dv)) (a : V) :
    Integrable (fun z : Phase V => ‖_root_.fderiv ℝ p (z+(a,0))‖) (dx.prod dv) ∧
    (∫ z : Phase V, ‖_root_.fderiv ℝ p (z+(a,0))‖ ∂dx.prod dv) =
      ∫ z, ‖_root_.fderiv ℝ p z‖ ∂dx.prod dv := by
  have hh : Stable D (fun z => ‖_root_.fderiv ℝ p z‖) :=
    fun x z => congrArg norm (hs.fderiv x z)
  refine ⟨?_,hh.translate_integral (measurable_fderiv ℝ p).norm a⟩
  have ht := (D.preserve a).prod (MeasurePreserving.id dv)
  refine (ht.integrable_comp_of_integrable hi).congr (ae_of_all _ fun z => ?_)
  have he : Prod.map (fun x => D.wrap (x+a)) id z = D.reducePhase (z+(a,0)) :=
    Prod.ext rfl (add_zero _).symm
  change ‖_root_.fderiv ℝ p (Prod.map (fun x => D.wrap (x+a)) id z)‖ = _
  rw [he]
  exact hh.reduce (z+(a,0))

variable [μ.IsAddHaarMeasure]

theorem variation_translate (hm : dx.prod dv ≪ μ) (hp : Regular (dx.prod dv) D.reducePhase L A p)
    (hs : Stable D p) (hi : Integrable (fun z => ‖_root_.fderiv ℝ p z‖) (dx.prod dv)) (a : V) :
    variation (dx.prod dv) (fun z => p (z+(a,0))) p ≤
      (∫ z, ‖_root_.fderiv ℝ p z‖ ∂dx.prod dv) * ‖a‖ := by
  let ν := volume.restrict (Icc (0 : ℝ) 1)
  let u : Phase V := (a,0)
  let G (z : Phase V) (t : ℝ) := ‖_root_.fderiv ℝ p (z+t • u)‖ * ‖a‖
  have hn (z t) : 0 ≤ G z t := by unfold G; positivity
  have he (t : ℝ) : Integrable (fun z => G z t) (dx.prod dv) ∧
      (∫ z, G z t ∂dx.prod dv) = (∫ z, ‖_root_.fderiv ℝ p z‖ ∂dx.prod dv) * ‖a‖ := by
    have h := hs.translate_gradient hi (t • a)
    have hu : t • u = (t • a,0) := by simp [u]
    simp only [G,hu,integral_mul_const,h.2]
    exact ⟨h.1.mul_const _,trivial⟩
  have hg : Integrable (Function.uncurry G) ((dx.prod dv).prod ν) := by
    have hme : Measurable (Function.uncurry G) :=
      (((measurable_fderiv ℝ p).comp
        (measurable_fst.add (measurable_snd.smul measurable_const))).norm.mul measurable_const)
    refine (integrable_prod_iff' hme.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun t => (he t).1,?_⟩
    simp only [Function.uncurry,Real.norm_of_nonneg (hn _ _),(he _).2]
    exact integrable_const _
  have hd := hm.ae_le (segment_difference (μ := μ)
    (LipschitzWith.of_dist_le_mul (K := ⟨L,hp.positive⟩) hp.lip) u)
  refine (integral_mono_ae (((hs.translate_density hp.toDensity a).integrable.sub
    hp.integrable).abs) hg.integral_prod_left ?_).trans ?_
  · filter_upwards [hd,hg.prod_right_ae] with z hz hzi
    change |p (z+u)-p z| ≤ ∫ t, G z t ∂ν
    rw [← hz,← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hzi (ae_of_all _ fun t => ?_)
    have hu : ‖u‖ = ‖a‖ := by simp [u]
    exact ((fderiv ℝ p (z+t • u)).le_opNorm u).trans (by rw [hu])
  · change (∫ z, ∫ t, G z t ∂ν ∂dx.prod dv) ≤ _
    rw [integral_integral_swap hg]
    simp [ν,(he _).2,Measure.real]


end
end JabinWang.JFA.Split
