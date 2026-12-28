import JabinWang.MomentTorusSlice

/-!
# The Sobolev assumptions and curvature rate of Theorem 1 from score moments
-/

namespace JabinWang

open MeasureTheory Filter Set Finset FirstOrder Inviscid
open scoped ENNReal NNReal Topology ContDiff

variable {d n : ℕ} {j : Fin d} {u v f g : Cell d → ℝ}
  {s b : Fin d → Cell d → ℝ} {H : Fin d → Fin d → Cell d → ℝ}
  {r : ℝ → Cell d → ℝ} {p t T M B C R G L c : ℝ}

namespace Inviscid.MomentReference

noncomputable def rowRate (d : ℕ) (G M : ℝ) :=
  densityRowRate d (densityFloor d G) (densityCeiling d G) M

theorem rate_nonneg (hr : MomentReference r T G M) : 0 ≤ rowRate d G M :=
  densityRowRate_nonneg _ _ (densityCeiling_nonneg _ hr.score_nonneg) hr.hessian_nonneg

theorem derivatives (hr : MomentReference r T G M) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∃ g A, TorusWeakHessian (r t) g A ∧
      ∀ j i, LpGrowth (torusVolume d) (A j i) (rowRate d G M) := by
  filter_upwards [hr.range,hr.hessian,hr.score] with t ht hh hs
  exact hh.density_hessian hr.hessian_nonneg (densityFloor_pos _ _)
    (densityCeiling_nonneg _ hr.score_nonneg) hs.choose_spec.1.periodic ht

theorem torus_reference (hr : MomentReference r T G M) :
    TorusReference r T (densityFloor d G) := by
  have hw := hr.first_order
  refine ⟨hr.measurable,hr.periodic,hr.initial,hw.lower,fun p hp => ?_⟩
  refine ⟨max (max (densityCeiling d G) (momentDerivative d G M)) (p * (2 * rowRate d G M)),
    (hw.density_nonneg.trans (le_max_left _ _)).trans (le_max_left _ _),?_⟩
  filter_upwards [hw.spatial,hr.derivatives] with t ht hd
  obtain ⟨g,A,ha,hg⟩ := hd
  exact ha.sobolev hr.measurable ht hw.density_nonneg hw.gradient_nonneg hr.rate_nonneg hg hp

theorem slope (hr : MomentReference r T G M) :
    HessianSlope (kernelFields 0 0 (canonicalGrad r) (canonicalHess r)) T (2 * rowRate d G M) := by
  intro p hp
  filter_upwards [hr.derivatives] with t ht
  obtain ⟨g,A,ha,hg⟩ := ht
  exact fun k => (ha.canonical_growth hg k).real_exponent hr.rate_nonneg hp

/-- In particular the coefficient displayed after Theorem 1 is
finite. The bound uses no time-dependent choice of derivative witnesses. -/
theorem curvature (hr : MomentReference r T G M) :
    curvatureRate r T ≤ ENNReal.ofReal ((d*d : ℕ) * (2 * rowRate d G M)) :=
  curvatureRate_of_slope (mul_nonneg zero_le_two hr.rate_nonneg) hr.slope

theorem curvature_finite (hr : MomentReference r T G M) :
    curvatureRate r T ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top hr.curvature

end Inviscid.MomentReference
end JabinWang
