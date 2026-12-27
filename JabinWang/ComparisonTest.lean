import JabinWang.ComparisonLog
import JabinWang.ComparisonActions

/-!
# Testing the material derivative with a single smooth logarithm
-/

namespace JabinWang

open MeasureTheory Set Filter InteractionFields
open scoped ENNReal Topology RealInnerProductSpace

namespace RoughReference

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {u w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {P Q : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s σ τ θ β K G B c M : ℝ}

open Inviscid

namespace Profile

theorem time_test {φ : ℝ × Cell d → ℝ} (h : Test φ) : Test (timeDerivative φ) := by
  refine ⟨(h.smooth.fderiv_right (by simp)).clm_apply contDiff_const, ?_⟩
  intro b z
  unfold timeDerivative
  rw [← fderiv_comp_add_right,
    show (fun w => φ (w + (0, fun i => (b i : ℝ)))) = φ from funext (h.periodic b)]

theorem drift (h : Profile r c G) (hs : s ∈ Icc 0 t) (he : Orthonormal ℝ e)
    (hk : KernelSplit κ W U K) (hF : BoundedDivergence F f e)
    [IsFiniteMeasure (particleLaw (Measure.pi fun _ => torusVolume d) q s)]
    (hi : ∀ i : Fin N, Integrable (fun z => F (z.2 i))
      (particleLaw (Measure.pi fun _ => torusVolume d) q s)) (i : Fin N) :
    Integrable ((velocityData W U r e F f).lift i)
      (particleLaw (Measure.pi fun _ => torusVolume d) q s) := by
  obtain ⟨M, hM, hsl⟩ := h.slab W U t
  obtain ⟨C, hC⟩ := hk.bounded_mean he hsl hM
  have hm : StronglyMeasurable (Function.uncurry (velocityData W U r e F f).drift) :=
    hk.drift_measurable hF.distributional.externalField hsl.measurable (h.grad W U)
  refine ((hi i).norm.add (integrable_const C)).mono'
    (hm.comp_measurable (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).aestronglyMeasurable ?_
  filter_upwards [particleLaw_ae_first q hs hC] with z hz
  exact (norm_add_le _ _).trans (add_le_add le_rfl (hz (z.2 i)).1)

noncomputable abbrev testData (e : Fin d → E) (r : ℝ → Cell d → ℝ) :=
  classicalTest e (fun z : ℝ × Cell d => Real.log (r z.1 z.2))

noncomputable abbrev tests (N : ℕ) (e : Fin d → E) (r : ℝ → Cell d → ℝ)
    (R : ReferenceEquation (Cell d) E) :=
  materialTests N e R (fun _ _ => testData e r)

/-- A constant approximating sequence is sufficient at this stage.
The material derivative is integrated in L¹, even if the external
velocity has no second moment under the particle law. -/
theorem closure (h : Profile r c G) (he : Orthonormal ℝ e) (W U F f)
    [IsFiniteMeasure (particleLaw (Measure.pi fun _ => torusVolume d) q s)]
    (hend : ∀ a ∈ ({0,s} : Set ℝ), EntropyEndpoint (Measure.pi fun _ => torusVolume d)
      (q a) (productDensity N (r a)))
    (hi : ∀ i : Fin N, Integrable ((velocityData W U r e F f).lift i)
      (particleLaw (Measure.pi fun _ => torusVolume d) q s)) :
    let P := fields W U r
    let R := velocityData W U r e F f
    LogTestClosure (torusVolume d) q r P e (materialEquation P e R) (tests N e r R) s := by
  intro P R
  let A := testData e r
  let V := materialTest R A
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  let μ := particleLaw m q s
  have ht := particleLaw_time m q s
  have hg (i : Fin N) : MemLp ((A.lift N).grad i) ∞ μ := h.log_test.vector_top ht e i
  have hd (i : Fin N) : Integrable (V.dt ∘ timePosition i) μ :=
    (((time_test h.log_test).top ht i).integrable le_top).add
      (integrable_inner_of_top (hi i) (hg i))
  have ha : A = ParticleTest.logData r P e R := h.log_data he W U F f
  have hv : V = ParticleTest.logData r P e (materialEquation P e R) := by
    rw [show V = materialTest R A from rfl, ha, materialTest_log]
  refine ⟨fun _ => V.lift N, fun _ => ⟨0, 0, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro a has
    have hv' : (V.lift N).value a = fun x => Real.log (productDensity N (r a) x) := by
      funext x
      exact (log_productDensity (fun i => h.pos a (x i))).symm
    simp only [hv']
    exact LpApproximation.const (memLp_one_iff_integrable.mpr (hend a has).test)
  · have hdt : (V.lift N).dt = liftRatio N r (materialEquation P e R).dt := by rw [hv]; rfl
    rw [← hdt]
    have hsum : Integrable (fun z => ∑ i : Fin N, V.dt (timePosition i z)) μ :=
      integrable_finset_sum Finset.univ fun i _ => hd i
    exact LpApproximation.const (memLp_one_iff_integrable.mpr hsum)
  · intro i
    have hgr : (V.lift N).grad i = referenceScore e r P i := by rw [hv]; rfl
    rw [← hgr]
    exact LpApproximation.const ((hg i).mono_exponent le_top)
  · intro i k
    have heq : (tests N e r R).hessian (V.lift N) i k = A.hessian k ∘ timePosition i :=
      torusTests_hessian he _ i k
    have hk : A.hessian k ∘ timePosition i = logHessian r P e i k := by rw [ha]; rfl
    simp only [heq, ← hk]
    let j := finProdFinEquiv.symm k
    exact LpApproximation.const ((((h.log_test.derivative j.1).derivative j.2).top ht i).mono_exponent
      le_top)

end Profile

end RoughReference

end JabinWang
