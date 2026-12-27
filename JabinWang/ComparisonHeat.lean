import JabinWang.ComparisonSmoothing
import JabinWang.ComparisonClosure

/-!
# The heat operator on the logarithm of a mollified density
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

variable {p a b : ℝ × Cell d → ℝ} {g : ℝ → Fin d → Cell d → ℝ}
  {R₀ C L J : ℝ} {vₙ : ℕ → ℝ × Cell d → ℝ}
  {gₙ : ℕ → ℝ → Fin d → Cell d → ℝ}

noncomputable abbrev logMollified (p : ℝ × Cell d → ℝ) (n : ℕ) (z : ℝ × Cell d) :=
  Real.log (mollifiedTest p n z)

theorem mollified_log_time (hp : RegularDensity p g c B C)
    (hc : 0 < c) (hC : 0 ≤ C) (hv : LipschitzTest p a g C)
    (hm : ∀ u, (∫ x, p (u,x) ∂torusVolume d) = 1) (n : ℕ) :
    timeDerivative (logMollified p n) = fun z => mollifiedTest a n z / mollifiedTest p n z := by
  funext z
  have ht := (mollified_profile hp hc hC hv hm n).log_time z.1 z.2
  have he : deriv (fun b => mollifiedTest p n (b,z.2)) z.1 = mollifiedTest a n z :=
    ((hv.smooth n).time z.1 z.2).symm.trans (hv.time.smoothSeq hp.continuous.locallyIntegrable n z)
  exact ht.trans (congrArg (· / mollifiedTest p n z) he)

theorem mollified_log_time_limit (hp : RegularDensity p g c B C)
    (hc : 0 < c) (hC : 0 ≤ C) (hv : LipschitzTest p a g C)
    (hm : ∀ u, (∫ x, p (u,x) ∂torusVolume d) = 1)
    (hq : ProbabilityData q t) (hs : s ∈ Icc 0 t) (i : Fin N) :
    IntegralLimit (particleLaw (jointVolume N d) q s)
      (fun n => timeDerivative (logMollified p n) ∘ timePosition i)
      ((fun z => a z / p z) ∘ timePosition i) := by
  haveI := hq.spacetime_finite hs.2
  obtain ⟨R, hr⟩ := hv.time_bound
  have hi := bounded_local hv.time_measurable hr
  simp only [mollified_log_time hp hc hC hv hm]
  have hu := mollification hp hc hC hv hm t
  refine IntegralLimit.dominated (fun n => ((((smoothSeq_smooth hi n).continuous.measurable).div
    (hu.seq n).continuous.measurable).comp (timePosition_measurable i)).aestronglyMeasurable)
    (integrable_const (R/c)) ?_ ?_
  · exact fun n => ae_of_all _ fun z =>
      quotient_bound hc (lower_mollified hp n (timePosition i z)) (smoothSeq_bound hr n _)
  · filter_upwards [particleLaw_ae_cell q hs ((cellSlab_ac d t).ae_le (smoothSeq_ae hi))] with z hz
    exact (hz i).div (hu.values (timePosition i z)) (hc.trans_le (hp.lower _)).ne'

/-- Use the joint particle gradient to pass the Laplacian to the
limit. The transport source is only integrable under the particle
law. No norm estimate on the mollified Laplacians is used. -/
theorem Path.heat_limit (h : Path q w e F f κ W U τ t)
    (hp : RegularDensity p g c B C) (hc : 0 < c) (hC : 0 ≤ C)
    (hv : LipschitzTest p a g C) (hm : ∀ u, (∫ x, p (u,x) ∂torusVolume d) = 1)
    (hw : WeakHeat σ g a b C t) (hb : SourceBound F b R₀ t) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), Tendsto
      (fun n => integrated q (heatOperator σ (logMollified p n)) s)
      atTop (𝓝 (integrated q (logHeat e σ p b g) s)) := by
  have hs := mollified_profile hp hc hC hv hm
  have hl := hw.log h.basis hv hc hp.lower (ae_of_all _ hp.slices)
  have hf := hb.log h.basis hv hc hp.lower σ
  have hg : GradientLimit (fun n => testGradient (logMollified p n))
      (quotientGradient p g) (C/c) t := by
    have he (n) : testGradient (logMollified p n) =
        quotientGradient (mollifiedTest p n) (testGradient (mollifiedTest p n)) :=
      (hs n).logarithmic_gradient
    simp only [he]
    exact (mollification hp hc hC hv hm t).scores
  filter_upwards [h.current, ae_restrict_mem measurableSet_Icc] with s hi hst
  exact (hl.integralLimit (φ := logMollified p) (fun n => (hs n).log_test) hg
    h.probability hst (fun _ => h.gradients hst)
    (mollified_log_time_limit hp hc hC hv hm h.probability hst)
    (fun i => hf.integrable h.probability hst i (hi i))).tendsto

end RoughReference

end JabinWang
