import JabinWang.JFA.CutVariation
import JabinWang.JFA.TorusRepresentative

/-!
# Localizing a periodic lift without cutting velocity tails

Keep the entire velocity line and a neighborhood of the closed cell.
The compact set of positions controls all L¹ norms through the same
finite family of translates.
-/

namespace JabinWang.JFA.TorusCell
open MeasureTheory Set Filter
open scoped ContDiff RealInnerProductSpace ENNReal Topology
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {C : TorusCell V} {dx dv : Measure V} [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure]
  {d : ℕ} {e : OrthonormalBasis (Fin d) ℝ V}
  {q : ℝ → Phase V → ℝ} {K : V → V → V} {X : Point V → V} {S : ℝ → Phase V → V}
  {σ T δ θ M : ℝ}

structure Window (C : TorusCell V) (χ : Phase V → ℝ) (s : Set V) (L : ℝ) : Prop where
  compact : IsCompact s
  smooth : ContDiff ℝ ∞ χ
  value : ∀ z, χ z ∈ Icc (0:ℝ) 1
  one : ∀ z ∈ C.strip, χ z = 1
  outside : ∀ z ∉ s ×ˢ (univ : Set V), χ z = 0 ∧ fderiv ℝ χ z = 0
  nonneg : 0 ≤ L
  derivative : ∀ z u, ‖fderiv ℝ χ z u‖ ≤ L * ‖u‖

omit [MeasurableSpace V] [BorelSpace V] in
theorem window (C : TorusCell V) : ∃ χ s L, C.Window χ s L := by
  let φ := bump V C.size_pos
  let χ : Phase V → ℝ := φ ∘ Prod.fst
  have hd : ContDiff ℝ ∞ (φ : V → ℝ) := φ.contDiff
  obtain ⟨L,hL⟩ := (φ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hd.continuous_fderiv (by simp))
  have he (z : Phase V) : fderiv ℝ χ z =
      (fderiv ℝ (φ : V → ℝ) z.1).comp (ContinuousLinearMap.fst ℝ V V) :=
    ((hd.differentiable (by simp) _).hasFDerivAt.comp z hasFDerivAt_fst).fderiv
  refine ⟨χ,tsupport (φ : V → ℝ),L,φ.hasCompactSupport.isCompact,hd.comp contDiff_fst,
    fun z => ⟨φ.nonneg,φ.le_one⟩,?_,?_,(norm_nonneg _).trans (hL 0),?_⟩
  · intro z hz
    apply φ.one_of_mem_closedBall
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (C.bounded (C.region_closed hz.1)).le
  · intro z hz
    have ho : z.1 ∉ tsupport (φ : V → ℝ) := fun hh => hz ⟨hh,mem_univ _⟩
    exact ⟨image_eq_zero_of_notMem_tsupport (f := (φ : V → ℝ)) ho,by rw [he,fderiv_of_notMem_tsupport ℝ ho]; rfl⟩
  · intro z u
    rw [he]
    exact ((fderiv ℝ (φ : V → ℝ) z.1).le_opNorm u.1).trans (mul_le_mul (hL _)
      (by rw [Prod.norm_def]; exact le_max_left _ _) (norm_nonneg _)
      ((norm_nonneg _).trans (hL 0)))

variable {χ : Phase V → ℝ} {s : Set V} {L : ℝ}

namespace Window
variable (w : C.Window χ s L)
include w

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem bound (z : Phase V) : ‖χ z‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (w.value z).1]
  exact (w.value z).2

theorem integrable (h : C.Sobolev dx dv q X S T) (t) (ht : t ∈ Icc 0 T) :
    Integrable (fun z => q t z * χ z) (dx.prod dv) := by
  obtain ⟨_,_,hb⟩ := C.strip_bound dx dv w.compact
  exact integrable_cut (hb (q t) (h.periodic.slice t) (h.path.density t ht).integrable).1
    w.smooth.continuous.measurable (fun z hz => (w.outside z hz).1) w.bound

theorem mass (h : C.Sobolev dx dv q X S T) (t) (ht : t ∈ Icc 0 T) :
    1 ≤ ∫ z, q t z * χ z ∂dx.prod dv := by
  have he : (∫ z in C.strip, q t z * χ z ∂dx.prod dv) = 1 := by
    rw [← C.phase_eq]
    refine (integral_congr_ae ?_).trans (h.path.density t ht).mass
    rw [C.phase_eq]
    exact (ae_restrict_mem C.strip_open.measurableSet).mono fun z hz => by simp only [w.one z hz,mul_one]
  rw [← he]
  exact integral_mono_measure Measure.restrict_le_self
    (ae_of_all _ fun z => mul_nonneg ((h.path.density t ht).nonneg z) (w.value z).1)
    (w.integrable h t ht)

omit [BorelSpace V] [FiniteDimensional ℝ V] [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure] in
theorem continuity (h : C.Strong dx dv K e q X S σ T δ θ) {ψ : Phase V → ℝ}
    (hd : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) :
    ContinuousOn (fun t => ∫ z, q t z * χ z * ψ z ∂dx.prod dv) (Icc 0 T) := by
  refine (h.continuity _ (w.smooth.mul hd) hs.mul_left).congr fun t ht => ?_
  have hp := h.path.density t ht
  rw [laws,density_integral hp.measurable (ae_of_all _ hp.nonneg)]
  simp only [mul_assoc]

end Window

end
end JabinWang.JFA.TorusCell
