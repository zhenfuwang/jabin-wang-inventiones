import JabinWang.JFA.ReferenceScore

/-!
# The extra conclusions of Proposition 2

The estimates retain the initial density and its specified weak
gradients. They include the polynomial implication for zero diffusion
and a velocity score ready for use in Theorem 2.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section

open Split
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {N d : ℕ} {M τ T L A k δ θ : ℝ} {K : V → V → V}
    {p f g : Phase V → ℝ} {q : ℝ → Phase V → ℝ} {W : Phase V → Phase V}
    {e : OrthonormalBasis (Fin d) ℝ V} {dx dv : Measure V} {μ : Measure (Phase V)}
    {ν : Measure (Phase V)} {X G : Phase V → V}

def initialIntegral (μ : Measure (Phase V)) (p : Phase V → ℝ) (X G : Phase V → V) (δ : ℝ) :=
  ∫ z, p z * Real.exp (δ * scoreSize p X G z) ∂μ

structure ReferenceEstimates (μ ν : Measure (Phase V)) (p : Phase V → ℝ)
    (X G : Phase V → V) (q : ℝ → Phase V → ℝ) (Y : Point V → V)
    (S : ℝ → Phase V → V) (τ T δ θ : ℝ) : Prop where
  initial : q 0 =ᵐ[ν] p
  continuous : Continuous (Function.uncurry q)
  dx : ∀ t v, WeakPartial ν (q t) (fun z => ⟪Y (t,z),v⟫) (v,0)
  dv : ∀ t v, WeakPartial ν (q t) (fun z => q t z * ⟪S t z,v⟫) (0,v)
  uniform : ∃ B ≥ 0, UniformLp μ q T B ∧ UniformLp μ (fun t z => Y (t,z)) T B ∧
    UniformLp μ (fun t z => velocityGradient q S (t,z)) T B
  exponential : ∀ t ∈ Icc 0 T, ExponentialBound (laws μ q t)
    (scoreSize (q t) (fun z => Y (t,z)) (fun z => velocityGradient q S (t,z))) δ θ
  polynomial : τ = 0 → ∀ k > 0, ∀ C ≥ 0,
    (∀ᵐ z ∂μ, scoreSize p X G z ≤ C * (1 + ‖z.1‖^k + ‖z.2‖^k)) →
    ∃ F ≥ 0, PolynomialScore μ S k (F * Real.exp (F*T)) T ∧
      ∀ t ∈ Icc 0 T, ∀ᵐ z ∂μ,
        scoreSize (q t) (fun y => Y (t,y)) (fun y => velocityGradient q S (t,y)) z ≤
          F * Real.exp (F*T) * (1 + ‖z.1‖^k + ‖z.2‖^k)

theorem SobolevDatum.estimates [ν.IsAddHaarMeasure] [SigmaFinite μ]
    (h : SobolevDatum μ ν p X G δ) (e : OrthonormalBasis (Fin d) ℝ V)
    (hm : μ ≪ ν) (hf : Regular μ W L A f) (he : f =ᵐ[ν] p)
    {r L' : ℝ} (hq : EnergyPath μ W f q τ T L' A r θ) :
    ReferenceEstimates μ ν p X G q (positionGradient q) (velocityScore q) τ T r θ := by
  refine ⟨by rw [hq.initial]; exact he,hq.joint,hq.dx_weak,hq.dv_weak,hq.all_exponents,
    hq.full_exponential,?_⟩
  intro h0 k hk C hC hg
  obtain ⟨F,hF,hr⟩ := hq.growth h0 (k/2) (by positivity) C hC (h.polynomial hf he e hm hg)
  have hu (t) (ht : t ∈ Icc 0 T) := hq.relative_score_at (k := k)
    (mul_nonneg hF (Real.exp_pos _).le) t (hr t ht)
  exact ⟨F,hF,hq.polynomial_score hu,hu⟩

variable {D : Translations dx} {dx₀ : Measure V} {l : V → V} {O : Set (Phase V)}
    [SigmaFinite dx] [IsLocallyFiniteMeasure dx] [dx₀.IsAddHaarMeasure] [dv.IsAddHaarMeasure]

theorem SobolevDatum.construct
    (h : SobolevDatum (dx.prod dv) (dx₀.prod dv) p X G δ) (hp : Stable D p)
    (ho : dx.prod dv = (dx₀.prod dv).restrict O) (hm : MeasurableSet O)
    (hK : BoundedForce (convolutionForce l) M) (hl : CompatibleKernel D l)
    (P : PositionPower D) (hτ : 0 ≤ τ) {b : Boundary (Phase V)}
    (hi : b.Interior (dx.prod dv)) (hw : Determines (dx.prod dv) D.reducePhase)
    (hs : Streaming (single V) b (vlasov D dv e τ hK).rule) :
    let θ := initialIntegral (dx.prod dv) p X G δ
    ∃ T q f L A, EnergyPath (dx.prod dv) D.reducePhase f q τ T L A (δ/2) θ ∧
      ReferenceEstimates (dx.prod dv) (dx₀.prod dv) p X G q
        (positionGradient q) (velocityScore q) τ T (δ/2) θ ∧
      KineticPDE (single V) (dx.prod dv) e q
        (singleScore (meanDrift (dx.prod dv) Prod.fst (convolutionForce l) q)) τ T b := by
  have ha : dx.prod dv ≪ dx₀.prod dv := by
    rw [ho]
    exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  obtain ⟨L,A,f,hf,hf'⟩ := h.profile ha rfl hp
  have he := h.transfer hf.toRegular hf' e ha
  obtain ⟨B,T,u⟩ := window_exists hK.nonneg h.positive (he.one_le hf.toDensity)
  obtain ⟨q,hq,hb⟩ := u.solve ho hm hK hl hf he P hτ hi hw hs
  exact ⟨T,q,f,_,A,hq,h.estimates e ha hf.toRegular hf' hq,hb⟩


end
end JabinWang.JFA
