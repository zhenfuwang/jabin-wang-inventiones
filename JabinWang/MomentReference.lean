import JabinWang.ScoreDensityDerivative
import JabinWang.Remark6Log

/-!
# A reference assumption in terms of weighted moments only
-/

namespace JabinWang
open MeasureTheory Set Inviscid

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f D : Cell d → ℝ} {K : Fin d → Cell d → ℝ}
  {r : ℝ → Cell d → ℝ} {c B C A L G M σ τ T : ℝ}
  {e : Fin d → E}

namespace Inviscid

/-- On almost every time slice, the first derivative of the density is
the density times a score. The norms of the score and logarithmic
Hessian grow at most linearly under the density law. Density bounds
and uniform spatial regularity are conclusions. -/
structure MomentReference (r : ℝ → Cell d → ℝ) (T G M : ℝ) : Prop where
  measurable : Measurable (Function.uncurry r)
  periodic : ∀ a : Fin d → ℤ, Function.Periodic (r 0) (fun i => (a i : ℝ))
  initial : (∫ x, r 0 x ∂torusVolume d) = 1
  nonneg : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ x ∂torusVolume d, 0 ≤ r t x
  mass : ∀ᵐ t ∂volume.restrict (Icc 0 T), (∫ x, r t x ∂torusVolume d) = 1
  score : ∀ᵐ t ∂volume.restrict (Icc 0 T), WeightedScoreSlice (r t) G
  hessian : ∀ᵐ t ∂volume.restrict (Icc 0 T), LogHessianSlice (r t) M
  score_nonneg : 0 ≤ G
  hessian_nonneg : 0 ≤ M

theorem MomentReference.range (hr : MomentReference r T G M) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ x ∂volume,
      r t x ∈ Icc (densityFloor d G) (densityCeiling d G) := by
  filter_upwards [hr.nonneg,hr.mass,hr.score] with t h0 hm hg
  exact hg.density_range (hr.measurable.comp measurable_prodMk_left) h0 hm hr.score_nonneg

theorem MomentReference.first_order (hr : MomentReference r T G M) :
    W1Reference r T (densityFloor d G) (densityCeiling d G) (momentDerivative d G M) := by
  refine ⟨hr.measurable,hr.periodic,hr.initial,
    hr.range.mono fun _ h => ae_restrict_of_ae (h.mono fun _ hx => hx.1),?_,
    densityCeiling_nonneg d hr.score_nonneg,
    momentDerivative_nonneg d hr.score_nonneg hr.hessian_nonneg⟩
  filter_upwards [hr.score,hr.hessian,hr.range] with _ hg hh hl
  exact hh.first_order hr.hessian_nonneg (densityFloor_pos d G) hg.choose_spec.1.periodic hl

theorem MomentReference.nonnegative (hr : MomentReference r T G M) :
    W1Reference r T 0 (densityCeiling d G) (momentDerivative d G M) :=
  { hr.first_order with lower := hr.nonneg }

/-- For the hypotheses used in Theorem 2, the original score moment
and equation (2) already supply the preceding data. -/
theorem W1Reference.moments (hr : W1Reference r T 0 B C) (hT : 0 ≤ T)
    (hG : 0 ≤ G) (hM : 0 ≤ M) (heq : FunctionFluxEquation K F r e σ T)
    (hg : ∀ᵐ t ∂volume.restrict (Icc 0 T), WeightedScoreSlice (r t) G)
    (hh : ∀ᵐ t ∂volume.restrict (Icc 0 T), LogHessianSlice (r t) M) :
    MomentReference r T G M :=
  ⟨hr.measurable,hr.periodic,hr.initial,hr.lower,hr.mass hT heq,hg,hh,hG,hM⟩

theorem W1Reference.log_moments (hr : W1Reference r T 0 B C)
    (e : OrthonormalBasis (Fin d) ℝ E) (hd : 0 < d) (hT : 0 < T)
    (hG : 0 ≤ G) (hM : 0 ≤ M) (hF : BoundedDivergence F f e)
    (hk : EssentialKernel K D A L) (heq : FunctionFluxEquation K F r e σ T)
    (hg : ∀ᵐ t ∂volume.restrict (Icc 0 T), LogGradientSlice (r t) G)
    (hh : ∀ᵐ t ∂volume.restrict (Icc 0 T), LogHessianSlice (r t) M) :
    MomentReference r T G M :=
  hr.moments hT.le hG hM heq (hr.from_log_gradient e hd hT hF hk heq hg) hh

end Inviscid
end JabinWang
