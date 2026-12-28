import JabinWang.SkewAction
import JabinWang.SkewAverage
import JabinWang.ComparisonHeat

/-!
# Exact cancellation between the particle current and the reference flux
-/

namespace JabinWang

open MeasureTheory Filter Set Inviscid
open scoped RealInnerProductSpace ENNReal Topology

noncomputable section

namespace Skew

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q ρ : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s T σ τ c B C R G h : ℝ} {p a b : ℝ × Cell d → ℝ}
  {g : ℝ → Fin d → Cell d → ℝ} {u : ℕ → ℝ → Fin d → Cell d → ℝ}

namespace Potential

variable (A : Potential d)

open RoughReference

/-- The two terms converge together against the full particle law.
No pointwise convergence of second derivatives or of the drift is used. -/
theorem heat_limit (he : Orthonormal ℝ e) (hq : ProbabilityData q t)
    (hF : FieldCurrent q F t) (hw : ∀ s ∈ Icc 0 t, GradientSlab q w e s)
    (hp : RegularDensity p g c B C) (hc : 0 < c) (hC : 0 ≤ C)
    (hv : LipschitzTest p a g C) (hm : ∀ u, (∫ x, p (u,x) ∂torusVolume d) = 1)
    (hd : DivergencePath (A.flux σ g) (fun z => a z - b z) (A.limitBound σ C) t)
    (hb : SourceBound F b R t) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), Tendsto
      (fun n => integrated q (heatOperator σ (logMollified p n)) s +
        gradientAction w e (A.flux 0 (testGradient (logMollified p n))) s)
      atTop (𝓝 (integrated q (logHeat e σ p b g) s)) := by
  have hs := mollified_profile hp hc hC hv hm
  have hf := hb.log he hv hc hp.lower σ
  have hg : GradientLimit (fun n => testGradient (logMollified p n))
      (quotientGradient p g) (C/c) t := by
    have hu (n) : testGradient (logMollified p n) =
        quotientGradient (mollifiedTest p n) (testGradient (mollifiedTest p n)) :=
      (hs n).logarithmic_gradient
    simp only [hu]
    exact (mollification hp hc hC hv hm t).scores
  filter_upwards [hF,ae_restrict_mem measurableSet_Icc] with s hi hst
  have hz := hw s hst
  have ha := mollified_log_time_limit hp hc hC hv hm hq hst
  have hl := IntegralLimit.moving (U := fun n => timeDerivative (logMollified p n)) ha
  have hid := A.log_integral he hp hv hc hd hst hz (fun i => (ha i).limit)
    (fun i => hf.integrable hq hst i (hi i))
  unfold integrated
  rw [← hid]
  refine (hl.tendsto.add ((A.limit hg σ).action hst.2 hz)).congr'
    (Eventually.of_forall fun n => ?_)
  have ht : Test (logMollified p n) := (hs n).log_test
  dsimp only
  rw [A.action_split (hg.seq n) hst.2 hz σ,
    ht.heat_integral (hg.seq n) σ hst hz (hl.seq n),add_assoc]

end Potential

end Skew

end

end JabinWang
