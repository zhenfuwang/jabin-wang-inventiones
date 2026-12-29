import JabinWang.JFA.InwardTime

/-!
# The distributional kinetic equation under convolution

Only interior test functions are used for the time derivative. Spatial
and velocity derivatives commute with the same convolution for the zero
extension in time. No derivatives of the force are taken.
-/

namespace JabinWang.JFA
open MeasureTheory Metric Set Filter
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {r : ℝ}

omit [MeasurableSpace V] [BorelSpace V] in
theorem smoothAt_inner {G : E → V} (hr : 0 < r) (hG : LocallyIntegrable G μ) (v : V) :
    smoothAt μ hr (fun y => ⟪v,G y⟫) = fun x => ⟪v,smoothAt μ hr G x⟫ := by
  funext x
  rw [smoothAt_eq,smoothAt_eq,← integral_inner (𝕜 := ℝ) (smoothAt_integrable hr hG x)]
  simp only [real_inner_smul_right, smul_eq_mul]

omit [MeasurableSpace V] [BorelSpace V] in
theorem smoothAt_partial {f : E → ℝ} {G : E → V} {w : E} {v : V}
    (hr : 0 < r) (hf : LocallyIntegrable f μ) (hG : LocallyIntegrable G μ)
    (hw : WeakPartial μ f (fun y => ⟪G y,v⟫) w) (x : E) :
    fderiv ℝ (smoothAt μ hr f) x w = ⟪smoothAt μ hr G x,v⟫ := by
  have h : fderiv ℝ (smoothAt μ hr f) x w = smoothAt μ hr (fun y => ⟪G y,v⟫) x :=
    hw.mollify (bump E hr) hf x
  rw [h, real_inner_comm]
  simp_rw [real_inner_comm v (G _), smoothAt_inner hr hG]

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
theorem inner_local {G : E → V} (hG : LocallyIntegrable G μ) (v : V) :
    LocallyIntegrable (fun y => ⟪v,G y⟫) μ := by
  rw [locallyIntegrable_iff]
  intro K hK
  exact (hG.integrableOn_isCompact hK).const_inner v

theorem reflected_partial {f : E → ℝ} (hr : 0 < r) (hf : LocallyIntegrable f μ) (x v : E) :
    (∫ y, f y * fderiv ℝ (fun z => (bump E hr).normed μ (x-z)) y v ∂μ) =
      -fderiv ℝ (smoothAt μ hr f) x v := by
  let φ := bump E hr
  have hd : ContDiff ℝ ∞ (φ.normed μ) := φ.contDiff_normed
  have he (y : E) : fderiv ℝ (fun z => (bump E hr).normed μ (x-z)) y v =
      -fderiv ℝ (φ.normed μ) (x - y) v := by
    have h : HasFDerivAt (fun z => (bump E hr).normed μ (x-z))
        ((fderiv ℝ (φ.normed μ) (x - y)).comp (-ContinuousLinearMap.id ℝ E)) y :=
      (hd.differentiable (by simp) _).hasFDerivAt.comp y
        ((hasFDerivAt_id (𝕜 := ℝ) y).const_sub x)
    rw [h.fderiv]
    simp
  rw [show smoothAt μ hr f = mollify μ φ f from rfl, fderiv_mollify φ hf]
  simp_rw [he,mul_neg,integral_neg]

variable {d : ℕ} {e : OrthonormalBasis (Fin d) ℝ V} {m : Measure (Point V)}
  {f R : Point V → ℝ} {G : Point V → V} {σ T : ℝ}

/-- The equation ∂ₜ f + R = σ divᵥ G on the open time interval. -/
def KineticEquation (m : Measure (Point V)) (e : OrthonormalBasis (Fin d) ℝ V)
    (f R : Point V → ℝ) (G : Point V → V) (σ T : ℝ) : Prop :=
  ∀ ψ : Point V → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ Ioo 0 T ×ˢ (univ : Set (Phase V)) →
      (∫ u, f u * fderiv ℝ ψ u (1,0,0) ∂m) =
      (∫ u, R u * ψ u ∂m) + σ * ∑ i, ∫ u, ⟪e i,G u⟫ * fderiv ℝ ψ u (0,0,e i) ∂m

variable [m.IsAddHaarMeasure]

theorem KineticEquation.smooth (h : KineticEquation m e f R G σ T)
    (hr : 0 < r) (hf : LocallyIntegrable f m) (hG : LocallyIntegrable G m)
    (x : Point V) (hx : closedBall x (2*r) ⊆ Ioo 0 T ×ˢ (univ : Set (Phase V))) :
    fderiv ℝ (smoothAt m hr f) x (1,0,0) + smoothAt m hr R x =
      σ * divV e (smoothAt m hr G) x := by
  let φ := bump (Point V) hr
  let ψ := fun y => φ.normed m (x-y)
  have hd : ContDiff ℝ ∞ (φ.normed m) := φ.contDiff_normed
  have hψ : ContDiff ℝ ∞ ψ := hd.comp (contDiff_const.sub contDiff_id)
  have hs : HasCompactSupport ψ :=
    (φ.hasCompactSupport_normed (μ := m)).comp_homeomorph (Homeomorph.subLeft x)
  have hk : tsupport ψ ⊆ Ioo 0 T ×ˢ (univ : Set (Phase V)) :=
    (closure_minimal (fun y hy => (bump_support (μ := m) hr (x := x) (y := y) hy).le)
      isClosed_closedBall).trans hx
  have he (i : Fin d) :
      (∫ y, ⟪e i,G y⟫ * fderiv ℝ ψ y (0,0,e i) ∂m) =
        -fderiv ℝ (fun z => ⟪e i,smoothAt m hr G z⟫) x (0,0,e i) := by
    rw [← smoothAt_inner hr hG]
    exact reflected_partial hr (inner_local hG _) _ _
  have hv := h ψ hψ hs hk
  have hR : (∫ y, R y * ψ y ∂m) = smoothAt m hr R x := by
    rw [smoothAt_eq]
    simp only [ψ,φ, smul_eq_mul, mul_comm]
  have ht : (∫ y, f y * fderiv ℝ ψ y (1,0,0) ∂m) =
      -fderiv ℝ (smoothAt m hr f) x (1,0,0) := reflected_partial hr hf _ _
  simp_rw [he,ht,hR,Finset.sum_neg_distrib,mul_neg] at hv
  unfold divV
  linarith

end
end JabinWang.JFA
