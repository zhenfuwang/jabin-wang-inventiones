import JabinWang.JFA.FieldRegularity
import JabinWang.JFA.AverageGradient

/-!
# Differentiating a transport map on the covering space

A lifted inverse is Lipschitz and commutes with the periods. Its
physical representative can be discontinuous across the cell faces.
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

variable {D : Translations dx} {C L' : ℝ} {S : Shuffle (dx.prod dv)}

structure Profile (D : Translations dx) (dv : Measure V) (L A : ℝ) (p : Phase V → ℝ) : Prop
    extends Regular (dx.prod dv) D.reducePhase L A p where
  stable : Stable D p

omit [InnerProductSpace ℝ V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem Profile.mono (hp : Profile D dv L A p) (h : L ≤ L') : Profile D dv L' A p :=
  ⟨⟨hp.toDensity,hp.positive.trans h,fun x y => (hp.lip x y).trans
    (mul_le_mul_of_nonneg_right h dist_nonneg),hp.bounded,hp.invariant⟩,hp.stable⟩

structure InverseLift (D : Translations dx) (μ : Measure (Phase V))
    (S : Shuffle (dx.prod dv)) (C : ℝ) where
  map : Phase V → Phase V
  preserve : MeasurePreserving map μ μ
  positive : 0 ≤ C
  lip : ∀ x y, dist (map x) (map y) ≤ C * dist x y
  commute : ∀ x z, map (z + (D.wrap x-x,0)) = map z + (D.wrap x-x,0)
  agree : ∀ z, S.back z = map z ∨ S.back z = D.reducePhase (map z)

namespace InverseLift
variable (R : InverseLift D μ S C)
include R

omit [InnerProductSpace ℝ V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem eq {E : Type*} {F : Phase V → E} (hs : Stable D F) (z : Phase V) :
    F (S.back z) = F (R.map z) := by
  rcases R.agree z with h|h
  · rw [h]
  rw [h,hs.reduce]

omit [InnerProductSpace ℝ V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem stable (hs : Stable D p) : Stable D (S.push p) := by
  intro x z
  change p (S.back _) = p (S.back _)
  rw [R.eq hs,R.eq hs,R.commute,hs x _]

omit [InnerProductSpace ℝ V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem profile (hp : Profile D dv L A p) : Profile D dv (L*C) A (S.push p) := by
  have h := R.stable hp.stable
  refine ⟨⟨S.density hp.toDensity,mul_nonneg hp.positive R.positive,?_,
    fun z => hp.bounded _,h.reduce⟩,h⟩
  intro x y
  change dist (p (S.back x)) (p (S.back y)) ≤ _
  rw [R.eq hp.stable,R.eq hp.stable,mul_assoc]
  exact (hp.lip _ _).trans (mul_le_mul_of_nonneg_left (R.lip _ _) hp.positive)

variable [μ.IsAddHaarMeasure]

theorem gradient (hm : dx.prod dv ≪ μ) (hp : Profile D dv L A p) :
    ∀ᵐ z ∂dx.prod dv, DifferentiableAt ℝ (S.push p) z ∧
      ‖fderiv ℝ (S.push p) z‖ ≤ ‖fderiv ℝ p (S.back z)‖ * C := by
  have hl := LipschitzWith.of_dist_le_mul (K := ⟨C,R.positive⟩) R.lip
  have h := LipschitzWith.of_dist_le_mul (K := ⟨L,hp.positive⟩) hp.lip
  have he : S.push p = p ∘ R.map := funext (R.eq hp.stable)
  rw [he]
  apply hm.ae_le
  filter_upwards [hl.ae_differentiableAt,
    R.preserve.quasiMeasurePreserving.ae h.ae_differentiableAt] with z hz hy
  have hh := hy.hasFDerivAt.comp z hz.hasFDerivAt
  refine ⟨hh.differentiableAt,?_⟩
  rw [hh.fderiv,R.eq hp.stable.fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz ℝ hl) (norm_nonneg _))

end InverseLift


end
end JabinWang.JFA.Split
