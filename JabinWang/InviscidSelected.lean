import JabinWang.InviscidRepresentative
import JabinWang.InviscidLipschitz
import JabinWang.LipschitzPartial

/-!
# Spatial derivatives and equation for the selected representative

Rademacher's theorem identifies the weak derivative of every
Lipschitz slice with its almost-everywhere Fréchet derivative.
The joint measurable choice also satisfies a pointwise bound.
Changes of representative preserve the original weak equation and
the extended-valued relative entropy estimate.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set Finset
open scoped NNReal ENNReal

variable {d N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {r : ℝ → Cell d → ℝ} {e : Fin d → E} {F : Cell d → E} {K : Fin d → Cell d → ℝ}
  {p : ℝ × Cell d → ℝ} {t c B C σ τ M R : ℝ}
  {ρ : ℝ → (Fin N → Cell d) → ℝ}

noncomputable def spatialGradient (p : ℝ × Cell d → ℝ) (q : ℝ) (j : Fin d) :=
  cellPartial j (fun x => p (q,x))

namespace SelectedDensity

theorem regular (h : SelectedDensity r p t c B C) (hC : 0 ≤ C) :
    RegularDensity p (spatialGradient p) c B C := by
  refine ⟨h.continuous, ?_, fun j => measurable_fderiv_apply_const_with_param ℝ
    (f := Function.curry p) h.continuous (Pi.single j 1), h.bounded⟩
  intro q
  have hl : LipschitzWith (⟨C,hC⟩ : ℝ≥0) (fun x => p (q,x)) :=
    LipschitzWith.of_dist_le_mul (h.spatial q)
  have hm (j) : Measurable (spatialGradient p q j) :=
    measurable_fderiv_apply_const ℝ (fun x => p (q,x)) (Pi.single j 1)
  have hb (j x) : |spatialGradient p q j x| ≤ C := lipschitz_partial_bound hl j x
  exact ⟨⟨h.periodic q, (integrable_const B).mono' hl.continuous.aestronglyMeasurable
    (ae_of_all _ fun x => h.bounded (q,x)), fun j => cellPartial_periodic (h.periodic q) j,
    fun j => (integrable_const C).mono' (hm j).aestronglyMeasurable (ae_of_all _ (hb j)),
    lipschitz_torus_partial hl (h.periodic q)⟩, hl.continuous,
    fun x => h.lower (q,x), hm, hb⟩

theorem positive (h : SelectedDensity r p t c B C) (hc : 0 < c) (hC : 0 ≤ C) :
    PositiveReference p (spatialGradient p) c B C :=
  ⟨h.regular hC, hc, h.mass, hC⟩

theorem velocity_eq (K : Fin d → Cell d → ℝ) (F : Cell d → E) (e : Fin d → E)
    {q : ℝ} (he : (fun x => p (q,x)) =ᵐ[volume] r q) :
    functionVelocity K F (Function.curry p) e q = functionVelocity K F r e q := by
  have hv (j : Fin d) (x : Cell d) :
      (∫ y, K j y * p (q,x-y) ∂torusVolume d) = ∫ y, K j y * r q (x-y) ∂torusVolume d := by
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [(Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae he]
      with y hy
    exact congrArg (K j y * ·) hy
  funext j x
  simp only [functionVelocity, Function.curry_apply, hv]

theorem equation (h : SelectedDensity r p t c B C) (ht : 0 ≤ t)
    (heq : FunctionFluxEquation K F r e σ t) :
    FunctionFluxEquation K F (Function.curry p) e σ t := by
  intro φ hφ hp hs
  refine Eq.trans ?_ ((heq φ hφ hp hs).trans (congrArg Neg.neg ?_))
  · refine congrArg₂ (· + ·) ?_ (integral_congr_ae
      ((show (fun x => p (0,x)) =ᵐ[torusVolume d] r 0 from ae_restrict_of_ae h.initial).mul
        (ae_eq_refl _)))
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le ht, restrict_Ioc_eq_restrict_Icc]
    filter_upwards [h.agree] with q hq
    exact integral_congr_ae ((show (fun x => p (q,x)) =ᵐ[torusVolume d] r q from
      ae_restrict_of_ae hq).mul (ae_eq_refl _))
  · apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le ht, restrict_Ioc_eq_restrict_Icc]
    filter_upwards [h.agree] with q hq
    rw [velocity_eq K F e hq]
    refine sum_congr rfl fun j _ => congrArg₂ (· + ·) (integral_congr_ae ?_)
      (congrArg (σ * ·) (integral_congr_ae ?_))
    · filter_upwards [ae_restrict_of_ae hq] with x hx
      simp only [Function.curry_apply, hx]
    · filter_upwards [ae_restrict_of_ae hq] with x hx
      simp only [Function.curry_apply, hx]

theorem transfer (h : SelectedDensity r p t c B C)
    (ha : LinearEstimate ρ (Function.curry p) M R σ τ t) :
    LinearEstimate ρ r M R σ τ t := by
  unfold LinearEstimate at ha ⊢
  dsimp only at ha ⊢
  have h0 := particleKL_congr (ν := torusVolume d) (ae_eq_refl (ρ 0))
    (show (Function.curry p) 0 =ᵐ[torusVolume d] r 0 from ae_restrict_of_ae h.initial)
  filter_upwards [h.agree, ha] with q hq hu
  rw [← h0, ← particleKL_congr (ν := torusVolume d) (ae_eq_refl (ρ q))
    (show (Function.curry p) q =ᵐ[torusVolume d] r q from ae_restrict_of_ae hq)]
  exact hu

end SelectedDensity
end JabinWang.Inviscid
