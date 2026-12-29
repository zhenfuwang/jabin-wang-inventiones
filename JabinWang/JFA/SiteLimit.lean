import JabinWang.JFA.DominatedTerms

/-!
# Testing the smooth approximations at a single site

The error from the reference equation is divided by a fixed positive
floor. The floor is sent to zero only after the approximation limit.
-/

namespace JabinWang.JFA
open MeasureTheory Filter Set
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

variable {ι Y V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y]
  [FiniteDimensional ℝ Y] [BorelSpace Y] {d : ℕ}
  {m : Measure Y} [SigmaFinite m] {μ : Measure (Phase V)} [SigmaFinite μ]
  {T t σ τ B M : ℝ} {e : OrthonormalBasis (Fin d) ℝ V} {X : Coordinates ι Y V}
  {p : ℝ → Y → ℝ} {b U : ℝ → Y → ι → V}
  {q : ℝ → Phase V → ℝ} {S a : ℝ → Phase V → V}
  {Q : ℕ → Point V → ℝ} {D : ℕ → Point V → V}

def localWork (X : Coordinates ι Y V) (A : ℝ → Y → ι → V)
    (H : Point V → V) (i : ι) (w : ℝ × Y) := ⟪H (X.view i w),A w.1 w.2 i⟫

def localCross (X : Coordinates ι Y V) (U : ℝ → Y → ι → V)
    (H : Point V → V) (τ σ : ℝ) (i : ι) (w : ℝ × Y) :=
  crossDiff τ σ (U w.1 w.2 i) (H (X.view i w))

namespace Approximation

variable (h : Approximation μ e a q S σ T B Q D) (hx : Projects X m μ)
  (hq : ∀ s ∈ Icc 0 T, Density μ (q s)) (hp : DensityPath m p T)
  (ha : Measurable (Function.uncurry a))

include h hx hq hp

omit [FiniteDimensional ℝ Y] [BorelSpace Y]
  [SigmaFinite m] [SigmaFinite μ] in
theorem pairing_limit (ht : t ∈ Icc 0 T) (n : ℕ) (i : ι) :
    Tendsto (fun j => pairing m p (logTest n (Q j) ∘ X.view i) t)
      atTop (𝓝 (pairing m p (logTest n (Function.uncurry q) ∘ X.view i) t)) := by
  haveI : IsProbabilityMeasure (laws m p t) := (hp.density t ht).probability
  let f j y := logTest n (Q j) (t,X.read i y)
  have hm j : Measurable (f j) := by
    exact ((h.smooth j).smooth_log n).continuous.measurable.comp
      (measurable_const.prodMk (hx i).measurable)
  have hc j y : ‖f j y‖ ≤ max |Real.log (level n)| |Real.log (B + 1)| :=
    (h.smooth j).logTest_bound n (h.upper j t ht _)
  refine (DominatedLimit.bounded hm (fun j => ae_of_all _ (hc j)) ?_).integral
  filter_upwards [(hx.pairing p t i).ae (h.trace t ht)] with y hy
  exact (Real.continuousAt_log (raised_pos (hq t ht) n (X.read i y)).ne').tendsto.comp
    (hy.add_const (level n))

include ha
omit hq in
theorem error_limit (ht : t ∈ Icc 0 T) (n : ℕ) (i : ι) :
    DominatedLimit (flow m p t)
      (fun j w => logError e a σ n (Q j) (D j) (X.view i w)) (fun _ => 0) := by
  haveI := (hp.restrict ht.2).finite
  have hx' := hx.flow p ht.2 i
  refine DominatedLimit.bounded (B := B / level n) ?_ ?_ ?_
  · intro j
    exact ((residual_measurable (h.smooth j) e ha σ).div
      ((h.smooth j).smooth.continuous.measurable.add_const (level n))).comp hx'.measurable
  · intro j
    have hu := hx'.ae (h.logError_bound n j)
    exact hu
  · filter_upwards [hx'.ae h.limit] with w hw
    have h0 := ge_of_tendsto' hw.1 (fun j => (h.smooth j).nonneg _)
    have hn := add_pos_of_nonneg_of_pos h0 (level_pos n)
    simpa [logError] using hw.2.2.div (hw.1.add_const (level n)) hn.ne'

variable [Fintype ι]
omit hp in
theorem at_site {R : Boundary Y} (hkin : KineticLaw X m p b U τ T R) (hd : Dissipates m p U τ T)
    (hσ : σ = 0 ∨ 0 < τ)
    (hb : ∀ s ∈ Icc 0 T, ∀ y i, ‖driftGap X.site b a s y i‖ ≤ M)
    (hQ : ∀ i j, R.Glued (Q j ∘ X.view i))
    (ht : t ∈ Icc 0 T) (n : ℕ) (i : ι) :
    let H := Function.uncurry (regularScore q S n)
    let A := driftGap X.site b a
    let L := logTest n (Function.uncurry q) ∘ X.view i
    Integrable (localWork X A H i) (flow m p t) ∧
    Integrable (localCross X U H τ σ i) (flow m p t) ∧
    pairing m p L t - pairing m p L 0 = (∫ w, localWork X A H i w ∂flow m p t) +
      (∫ w, localCross X U H τ σ i w ∂flow m p t) := by
  let P := flow m p t
  haveI : IsFiniteMeasure P := (hkin.path.restrict ht.2).finite
  let H := Function.uncurry (regularScore q S n)
  let G j := logGradient n (Q j) (D j)
  let A := driftGap X.site b a
  let E j (w : ℝ × Y) := logError e a σ n (Q j) (D j) (X.view i w)
  have hm j : Measurable (fun w => G j (X.view i w)) :=
    ((h.smooth j).smooth_logGradient n).continuous.measurable.comp (X.view i).continuous.measurable
  have hg j s (hs : s ∈ Icc 0 T) z : ‖G j (s,z)‖ ≤ (level n)⁻¹ * B :=
    (h.smooth j).logGradient_bound n (h.gradient j s hs z)
  have hg' j : ∀ᵐ w ∂P, ‖G j (X.view i w)‖ ≤ (level n)⁻¹ * B := by
    filter_upwards [flow_time m p t] with w hw
    exact hg j w.1 ⟨hw.1,hw.2.trans ht.2⟩ _
  have hl : ∀ᵐ w ∂P, Tendsto (fun j => G j (X.view i w)) atTop (𝓝 (H (X.view i w))) :=
    ((hx.flow p ht.2 i).ae (h.log_limit hq n)).mono fun _ hw => hw.1
  have hA : Measurable (fun w : ℝ × Y => A w.1 w.2 i) :=
    (hkin.drift i).sub (ha.comp (X.view i).continuous.measurable)
  have ha' : ∀ᵐ w ∂P, ‖A w.1 w.2 i‖ ≤ M := by
    filter_upwards [flow_time m p t] with w hw
    exact hb w.1 ⟨hw.1,hw.2.trans ht.2⟩ _ _
  have hw : DominatedLimit P (fun j => localWork X A (G j) i) (localWork X A H i) :=
    dominated_work hm hg' hl hA ha'
  have hc : DominatedLimit P (fun j => localCross X U (G j) τ σ i)
      (localCross X U H τ σ i) :=
    dominated_cross hm hg' hl (hkin.measurable i) (hkin.integrable_score hd hσ ht i)
  have herr : DominatedLimit P E (fun _ => 0) := h.error_limit hx hkin.path ha ht n i
  have hi := (hw.add hc).add herr
  refine ⟨hw.integrable_limit,hc.integrable_limit,?_⟩
  have h0 := left_mem_Icc.mpr (ht.1.trans ht.2)
  have hlim := (h.pairing_limit hx hq hkin.path ht n i).sub
    (h.pairing_limit hx hq hkin.path h0 n i)
  have hrs := hi.integral
  simp only [add_zero,integral_add hw.integrable_limit hc.integrable_limit] at hrs
  refine tendsto_nhds_unique (hlim.congr' (Eventually.of_forall fun j => ?_)) hrs
  exact hkin.pairedOn ht hσ i e ((h.smooth j).smooth_log n)
    (fun s hs z => (h.smooth j).logTest_bound n (h.upper j s hs z))
    ((h.smooth j).smooth_logGradient n) (hg j)
    ((hQ i j).comp (fun z => Real.log (z + level n))) (hi.integrable j)
    (fun w => (h.smooth j).material_identity n e a τ σ (X.view i w) _ _)

end Approximation
end
end JabinWang.JFA
