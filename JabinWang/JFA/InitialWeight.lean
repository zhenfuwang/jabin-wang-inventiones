import JabinWang.JFA.WeightedEntropy
import JabinWang.JFA.SmoothWeight

/-!
# Initial entropy compared with an auxiliary weight

A small positive moment of the likelihood ratio suffices. The resulting
bound is linear in the initial KL and the number of sites. In particular,
a uniform per-particle moment of position is not used here.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

variable {ι Y Z : Type*} [Fintype ι] [MeasurableSpace Y] [MeasurableSpace Z]
  {m : Measure Y} {μ : Measure Z} {p : Y → ℝ} {W q F : Z → ℝ} {x : Y → ι → Z}
  {δ θ β : ℝ}

def excess (q W : Z → ℝ) (z : Z) := max (Real.log (q z) + W z) 0

theorem ExponentialBound.sites (h : ExponentialBound (lawOfDensity μ q) F δ θ)
    (hx : Sites m μ x) (hq : Density μ q) :
    Integrable (fun y => Real.exp (δ * siteSum x F y)) (lawOfDensity m (siteProd x q)) ∧
      (∫ y, Real.exp (δ * siteSum x F y) ∂lawOfDensity m (siteProd x q)) ≤
        Real.exp (Fintype.card ι * θ) := by
  have hq' := hx.density hq
  rw [hq'.weighted,hq'.integral]
  have he : (fun y => siteProd x q y * Real.exp (δ * siteSum x F y)) =
      siteProd x (fun z => q z * Real.exp (δ * F z)) := by
    funext y
    simp only [siteSum,siteProd, Finset.mul_sum, Real.exp_sum,Finset.prod_mul_distrib]
  obtain ⟨hi,hv⟩ := hx.product _ ((hq.weighted _).mp h.integrable)
  rw [he,Real.exp_nat_mul]
  refine ⟨hi,hv.le.trans (pow_le_pow_left₀ (integral_nonneg fun z =>
    mul_nonneg (hq.nonneg z) (Real.exp_pos _).le) ?_ _)⟩
  rw [← hq.integral]
  exact h.bound.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp θ))

theorem ExponentialBound.tilt_sites (h : ExponentialBound (lawOfDensity μ q) F δ θ)
    (hx : Sites m μ x) (hq : Density μ q) (hp : Density m p)
    (hk : densityKL m p (siteProd x q) ≠ ∞) :
    Integrable (siteSum x F) (lawOfDensity m p) ∧
      (∫ y, siteSum x F y ∂lawOfDensity m p) ≤
        ((densityKL m p (siteProd x q)).toReal + Fintype.card ι * θ) / δ := by
  have hm : Measurable (siteSum x F) :=
    Finset.measurable_sum (f := fun i y => F (x y i)) Finset.univ (fun i _ =>
      h.measurable.comp (hx.measurable i))
  have hh := h.sites hx hq
  obtain ⟨hi,hb⟩ := kl_tilt hp (hx.density hq) hk (hm.const_mul δ)
    (fun _ => mul_nonneg h.positive.le (Finset.sum_nonneg fun _ _ => h.nonneg _)) hh.1 hh.2
  rw [integral_const_mul] at hb
  refine ⟨?_,(le_div_iff₀' h.positive).mpr hb⟩
  have he : (fun y => δ⁻¹ * (δ * siteSum x F y)) = siteSum x F :=
    funext fun _ => inv_mul_cancel_left₀ h.positive.ne' _
  exact he ▸ (hi.const_mul δ⁻¹)

/-- The additive cost in the initial comparison depends on the
one-particle estimate only. -/
theorem initial_weight (hx : Sites m μ x) (hq : Density μ q)
    (hW : TailWeight μ W β)
    (he : ExponentialBound (lawOfDensity μ q) (excess q W) δ θ)
    (hp : LogPair m p (siteProd x q)) :
    Integrable (siteSum x W) (lawOfDensity m p) ∧
      logMean m p p + (∫ y, siteSum x W y ∂lawOfDensity m p) ≤
        (densityKL m p (siteProd x q)).toReal +
          ((densityKL m p (siteProd x q)).toReal + Fintype.card ι * θ) / δ := by
  obtain ⟨hi,hb⟩ := he.tilt_sites hx hq hp.left hp.finite
  have hs : ∀ᵐ y ∂lawOfDensity m p, siteSum x W y ≤
      siteSum x (excess q W) y - Real.log (siteProd x q y) := by
    filter_upwards [site_positive hq.nonneg hp.positive] with y hy
    rw [siteProd,Real.log_prod _ _ (fun i _ => (hy i).ne'),le_sub_iff_add_le',siteSum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => le_max_left _ _
  have hm : Measurable (siteSum x W) :=
    Finset.measurable_sum (f := fun i y => W (x y i)) Finset.univ (fun i _ =>
      hW.measurable.comp (hx.measurable i))
  have hj : Integrable (siteSum x W) (lawOfDensity m p) := by
    refine (hi.sub hp.cross).mono' hm.aestronglyMeasurable ?_
    filter_upwards [hs] with y hy
    rw [Real.norm_of_nonneg (show 0 ≤ siteSum x W y from
      Finset.sum_nonneg fun _ _ => hW.nonneg _)]
    exact hy
  have hu := integral_mono_ae hj (hi.sub hp.cross) hs
  rw [integral_sub' hi hp.cross] at hu
  refine ⟨hj,?_⟩
  rw [hp.entropy_eq] at hb ⊢
  unfold logMean at hb ⊢
  linarith only [hu,hb]

variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A single, smooth auxiliary weight valid for every particle number. -/
def WeightData (μ : Measure Z) (q : Z → ℝ) : Prop :=
  ∃ W L β δ θ, SmoothWeight μ W L β ∧
    ExponentialBound (lawOfDensity μ q) (excess q W) δ θ

end
end JabinWang.JFA
