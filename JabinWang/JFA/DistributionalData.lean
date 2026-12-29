import JabinWang.JFA.TimeExtension

/-!
# Construction of kinetic data from the Sobolev slices

The time derivative is interpreted on the open interval. The extension
is only used to make ordinary space-time convolution available. It
does not assert the equation across an endpoint.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ContDiff RealInnerProductSpace
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {d : ℕ} {e : OrthonormalBasis (Fin d) ℝ V}
  {μ : Measure (Phase V)} [SigmaFinite μ]
  {f R : Point V → ℝ} {a : ℝ → Phase V → V} {X G : Point V → V} {σ T B : ℝ}

abbrev ambient {Y : Type*} [MeasurableSpace Y] (m : Measure Y) := (volume : Measure ℝ).prod m

omit [BorelSpace V] [FiniteDimensional ℝ V] in
theorem KineticEquation.extend (h : KineticEquation (cylinder μ T) e f R G σ T) :
    KineticEquation (ambient μ) e (timeZero T f) (timeZero T R) (timeZero T G) σ T := by
  intro ψ hψ hs hh
  have ht := h ψ hψ hs hh
  simp_rw [← integral_timeZero] at ht
  have h1 (g k : Point V → ℝ) (w : Point V) :
      timeZero T (fun y => g y * k y) w = timeZero T g w * k w := by
    simp [timeZero,ite_mul]
  have h2 (v : V) (w : Point V) :
      timeZero T (fun y => ⟪v,G y⟫) w = ⟪v,timeZero T G w⟫ := by
    unfold timeZero
    split <;> simp
  simp_rw [h1,h2] at ht
  exact ht

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem transport_timeZero (a : ℝ → Phase V → V) (X G : Point V → V) (T : ℝ) :
    timeZero T (transportTerm a X G) =
      transportTerm a (timeZero T X) (timeZero T G) := by
  funext w
  unfold transportTerm timeZero
  split <;> simp

theorem local_timeZero {Y F : Type*} [MeasurableSpace Y] [TopologicalSpace Y]
    [OpensMeasurableSpace Y] {m : Measure Y} [SigmaFinite m]
    [IsLocallyFiniteMeasure (ambient m)]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {g : ℝ × Y → F} (hg : Measurable g) (hB : 0 ≤ B) (hb : ∀ᵐ w ∂cylinder m T, ‖g w‖ ≤ B) :
    LocallyIntegrable (timeZero T g) (ambient m) := by
  refine (locallyIntegrable_const B).mono (timeZero_measurable hg T).aestronglyMeasurable ?_
  simpa only [Real.norm_of_nonneg hB] using timeZero_bound hB hb

variable [μ.IsAddHaarMeasure]

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem transport_estimate {u : Point V} (hB : 0 ≤ B)
    (hx : ‖X u‖ ≤ B) (hg : ‖G u‖ ≤ B) (ha : ‖a u.1 u.2‖ ≤ B) :
    ‖transportTerm a X G u‖ ≤ ‖B * ‖u.2.2‖ + B * B‖ := by
  unfold transportTerm
  refine (norm_add_le _ _).trans (le_trans (add_le_add ?_ ?_) (le_abs_self _))
  · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hg ha (norm_nonneg _) hB)

theorem transport_local (ha : Measurable (Function.uncurry a)) (hx : Measurable X)
    (hg : Measurable G) (hB : 0 ≤ B)
    (hX : ∀ᵐ w ∂cylinder μ T, ‖X w‖ ≤ B) (hG : ∀ᵐ w ∂cylinder μ T, ‖G w‖ ≤ B)
    (hA : ∀ s ∈ Icc 0 T, ∀ z, ‖a s z‖ ≤ B) :
    LocallyIntegrable (transportTerm a (timeZero T X) (timeZero T G)) (ambient μ) := by
  rw [← transport_timeZero]
  have hc : Continuous (fun w : Point V => B * ‖w.2.2‖ + B * B) :=
    (continuous_const.mul continuous_snd.snd.norm).add continuous_const
  have hm : Measurable (transportTerm a X G) :=
    (continuous_inner.measurable.comp (hx.prodMk measurable_snd.snd)).add
      (continuous_inner.measurable.comp (hg.prodMk ha))
  refine hc.locallyIntegrable.mono (timeZero_measurable hm T).aestronglyMeasurable ?_
  refine timeZero_ae (μ := μ) (T := T) (g := transportTerm a X G)
    (P := fun w val => ‖val‖ ≤ ‖B * ‖w.2.2‖ + B * B‖) ?_
    (fun _ => by simp)
  filter_upwards [hX,hG,cylinder_time μ T] with w hw hv ht
  exact transport_estimate (a := a) (G := G) (X := X) hB hw hv (hA _ ht _)

omit [μ.IsAddHaarMeasure] in
theorem extend_gradient (hf : LocallyIntegrable (timeZero T f) (ambient μ))
    (hg : LocallyIntegrable (timeZero T G) (ambient μ)) {v : V} {z : Phase V}
    (h : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      WeakPartial μ (fun y => f (s,y)) (fun y => ⟪G (s,y),v⟫) z) :
    WeakPartial (ambient μ) (timeZero T f) (fun y => ⟪timeZero T G y,v⟫) (0,z) := by
  have he : timeZero T (fun y => ⟪G y,v⟫) = fun y => ⟪timeZero T G y,v⟫ := by
    funext y
    unfold timeZero
    split <;> simp
  rw [← he]
  refine timeZero_partial hf ?_ h
  rw [he]
  simp_rw [real_inner_comm v]
  exact inner_local hg v

/-- A distributional Vlasov equation and the spatial part of the
W¹,∞ hypotheses on a finite time interval. -/
structure DistributionalData (μ : Measure (Phase V)) (e : OrthonormalBasis (Fin d) ℝ V)
    (a : ℝ → Phase V → V) (f : Point V → ℝ) (X G : Point V → V) (σ T B : ℝ) : Prop where
  positive : 0 < T
  nonneg : 0 ≤ B
  measurable : Measurable f
  space : Measurable X
  gradient : Measurable G
  drift : Measurable (Function.uncurry a)
  lower : ∀ᵐ u ∂cylinder μ T, 0 ≤ f u
  upper : ∀ u : Point V, u.1 ∈ Icc 0 T → ‖f u‖ ≤ B
  boundX : ∀ᵐ u ∂cylinder μ T, ‖X u‖ ≤ B
  boundG : ∀ᵐ u ∂cylinder μ T, ‖G u‖ ≤ B
  force : ∀ s ∈ Icc 0 T, ∀ z, ‖a s z‖ ≤ B
  dx : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ v,
    WeakPartial μ (fun z => f (s,z)) (fun z => ⟪X (s,z),v⟫) (v,0)
  dv : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ v,
    WeakPartial μ (fun z => f (s,z)) (fun z => ⟪G (s,z),v⟫) (0,v)
  equation : KineticEquation (cylinder μ T) e f (transportTerm a X G) G σ T

namespace DistributionalData
variable (h : DistributionalData μ e a f X G σ T B)
include h

theorem extend :
    KineticData (ambient μ) e a (timeZero T f) (timeZero T X) (timeZero T G) σ T B := by
  have hf := local_timeZero h.measurable h.nonneg ((cylinder_time μ T).mono h.upper)
  have hx := local_timeZero h.space h.nonneg h.boundX
  have hg := local_timeZero h.gradient h.nonneg h.boundG
  have he := h.equation.extend
  rw [transport_timeZero] at he
  exact ⟨h.positive,h.nonneg,hf,hx,hg,
    transport_local h.drift h.space h.gradient h.nonneg h.boundX h.boundG h.force,
    timeZero_ae (P := fun _ val => 0 ≤ val) h.lower (fun _ => le_rfl),
    fun w hw => by rw [timeZero_eq _ hw]; exact h.upper w hw,
    timeZero_bound h.nonneg h.boundX,timeZero_bound h.nonneg h.boundG,h.force,
    fun v => extend_gradient hf hx (h.dx.mono fun _ hs => hs v),
    fun v => extend_gradient hf hg (h.dv.mono fun _ hs => hs v),he⟩

theorem approximation {q : ℝ → Phase V → ℝ} {S : ℝ → Phase V → V}
    (hc : ContinuousOn f (Icc 0 T ×ˢ (univ : Set (Phase V))))
    (hf : ∀ s ∈ Icc 0 T, ∀ z, f (s,z) = q s z)
    (hg : ∀ᵐ u ∂cylinder μ T, G u = q u.1 u.2 • S u.1 u.2) :
    ∃ C Q D, Approximation μ e a q S σ T C Q D := by
  refine h.extend.approximation ?_ (hc.congr fun _ hw => timeZero_eq _ hw.1) ?_ ?_
  · rw [cylinder_eq]
    exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  · exact fun s hs z => (timeZero_eq f (w := (s,z)) hs).trans (hf s hs z)
  · filter_upwards [hg,cylinder_time μ T] with u hu ht
    exact (timeZero_eq G ht).trans hu

end DistributionalData
end
end JabinWang.JFA
