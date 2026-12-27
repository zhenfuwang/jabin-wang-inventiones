import JabinWang.WeightedScoreSlice
import JabinWang.Theorem2

/-!
# First-order data with a weighted score

The mean field equation supplies a continuous representative. The
spatial lower bound follows from the weighted score condition on the
original slices, independently of any bound on the logarithm. This
version is useful for the equal diffusion regime of Remark 6.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set FirstOrder
open scoped NNReal

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f D : Cell d → ℝ} {K : Fin d → Cell d → ℝ}
  {p : ℝ × Cell d → ℝ} {r : ℝ → Cell d → ℝ} {A B C c G L σ t : ℝ}

/-- A weak logarithmic gradient with the weighted growth used in Theorem 2. -/
def LogGradientSlice (v : Cell d → ℝ) (G : ℝ) : Prop :=
  ∃ s, TorusW11 (fun x => Real.log (v x)) s ∧ ScoreGrowth (law v) s G

theorem SelectedDensity.cell_lipschitz (h : SelectedDensity r p t c B C)
    (hC : 0 ≤ C) (q : ℝ) : CellLipschitz (fun x => p (q,x)) :=
  ⟨h.periodic q, ⟨C,hC⟩, LipschitzWith.of_dist_le_mul (h.spatial q)⟩

theorem W1Reference.weighted_lower (h : W1Reference r t 0 B C)
    (hp : SelectedDensity r p t 0 B (d * C)) (hG : 0 ≤ G)
    (hs : ∀ᵐ q ∂volume.restrict (Icc 0 t), WeightedScoreSlice (r q) G) :
    W1Reference r t (densityFloor d G) B C := by
  refine { h with lower := ?_ }
  filter_upwards [hs,hp.agree] with q hq he
  have hu := hp.cell_lipschitz (mul_nonneg (Nat.cast_nonneg _) h.gradient_nonneg) q
  have hl := hq.lower hu he (fun x => hp.lower (q,x)) (hp.mass q) hG
  exact ae_restrict_of_ae (he.mono fun x hx => (hl x).trans_eq hx)

theorem W1Reference.weighted (h : W1Reference r t 0 B C)
    (e : OrthonormalBasis (Fin d) ℝ E) (hd : 0 < d) (ht : 0 < t) (hG : 0 ≤ G)
    (hF : BoundedDivergence F f e) (hk : EssentialKernel K D A L)
    (heq : FunctionFluxEquation K F r e σ t)
    (hs : ∀ᵐ q ∂volume.restrict (Icc 0 t), WeightedScoreSlice (r q) G) :
    W1Reference r t (densityFloor d G) B C := by
  obtain ⟨J,H,hJ⟩ := hk.normalize hd
  obtain ⟨p,hp⟩ := h.select ht e.orthonormal hF hJ.kernel (functionFlux_congr heq hJ.agree)
  exact h.weighted_lower hp hG hs

theorem W1Reference.weighted_score (h : W1Reference r t c B C)
    (hp : SelectedDensity r p t c B (d * C)) (hc : 0 < c)
    (hs : ∀ᵐ q ∂volume.restrict (Icc 0 t), LogGradientSlice (r q) G) :
    ∀ᵐ q ∂volume.restrict (Icc 0 t), WeightedScoreSlice (r q) G := by
  have hv := hp.regular (mul_nonneg (Nat.cast_nonneg _) h.gradient_nonneg)
  filter_upwards [hs,hp.agree,h.spatial] with q hq he hw
  obtain ⟨s,ht,hg⟩ := hq
  exact ⟨s, (hv.slices q).score_product hc (fun x => (Real.le_norm_self _).trans
    (hp.bounded (q,x))) he hw.periodic ht, hg⟩

theorem SelectedDensity.weighted_moments (h : SelectedDensity r p t c B C) (hC : 0 ≤ C)
    (hc : 0 < c) (hA : 0 ≤ A) (hL : 0 ≤ L) (hG : 0 ≤ G)
    (hs : ∀ᵐ q ∂volume.restrict (Icc 0 t), WeightedScoreSlice (r q) G)
    (hv : ∀ j x, |K j x| ≤ A) (hb : ∀ x, |D x| ≤ L) :
    MomentPath K D (Function.curry p) (quotientGradient p (spatialGradient p)) A L G t := by
  have hr := h.regular hC
  refine ⟨(hr.score hc t).measurable, ?_⟩
  filter_upwards [hs,h.agree] with q hq he
  exact ⟨hr.score_slice hc (h.mass q), hA, hL, hG, hb, Or.inl
    ⟨hv, hq.growth (h.cell_lipschitz hC q) he (fun x => hc.trans_le (h.lower (q,x)))⟩⟩

end JabinWang.Inviscid
