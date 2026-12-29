import JabinWang.JFA.SobolevDatum

/-!
# Identifying the gradients of a Lipschitz representative

A finite basis gives a common exceptional set for both weak gradients.
No pointwise derivative is required of the original representative.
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

variable [ν.IsAddHaarMeasure]

theorem derivative_identify {v : Phase V} (hf : Regular μ W L A f)
    (he : f =ᵐ[ν] p) (hg : MemLp g ∞ ν) (hw : WeakPartial ν p g v) :
    (fun z => fderiv ℝ f z v) =ᵐ[ν] g := by
  have hi : MemLp (fun z => fderiv ℝ f z v) ∞ ν :=
    memLp_top_of_bound (derivative_measurable f v).aestronglyMeasurable (L*‖v‖)
      (ae_of_all _ fun z => hf.direction_bound z v)
  have hd := weak_differential (μ := ν)
    (LipschitzWith.of_dist_le_mul (K := ⟨L,hf.positive⟩) hf.lip) v
  refine ae_eq_of_integral_contDiff_smul_eq (hi.locallyIntegrable le_top)
    (hg.locallyIntegrable le_top) ?_
  intro ψ hψ hc
  have hh := neg_injective ((hd ψ hψ hc).symm.trans
    (partial_congr hw he.symm (ae_eq_refl g) ψ hψ hc))
  simpa only [smul_eq_mul,mul_comm] using hh

omit [ν.IsAddHaarMeasure] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem inner_identify (e : OrthonormalBasis (Fin d) ℝ V)
    (h : ∀ v, ∀ᵐ z ∂ν, ⟪X z,v⟫ = ⟪G z,v⟫) : X =ᵐ[ν] G := by
  filter_upwards [ae_all_iff.mpr fun i => h (e i)] with z hz
  refine (e.sum_repr' (X z)).symm.trans (Eq.trans ?_ (e.sum_repr' (G z)))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm,hz i,real_inner_comm]

namespace SobolevDatum
variable (h : SobolevDatum μ ν p X G δ)
    (hf : Regular μ W L A f) (he : f =ᵐ[ν] p)
include h hf he

theorem identify (e : OrthonormalBasis (Fin d) ℝ V) :
    (fun z => dxVector (fderiv ℝ f z)) =ᵐ[ν] X ∧
    (fun z => dvVector (fderiv ℝ f z)) =ᵐ[ν] G := by
  constructor
  · apply inner_identify e
    intro v
    filter_upwards [derivative_identify hf he (h.position.inner_const v) (h.dx v)] with z hz
    exact (dx_pair _ _).trans hz
  · apply inner_identify e
    intro v
    filter_upwards [derivative_identify hf he (h.velocity.inner_const v) (h.dv v)] with z hz
    exact (dv_pair _ _).trans hz

theorem norm_eq (e : OrthonormalBasis (Fin d) ℝ V) :
    ∀ᵐ z ∂ν, ‖fderiv ℝ f z‖ = ‖X z‖ + ‖G z‖ := by
  obtain ⟨hx,hv⟩ := h.identify hf he e
  filter_upwards [hx,hv] with z h1 h2
  exact (differential_norm _).trans (congrArg₂ (· + ·) (congrArg norm h1) (congrArg norm h2))

theorem transfer (e : OrthonormalBasis (Fin d) ℝ V) (hm : μ ≪ ν) :
    EnergyBound μ f δ (∫ z, p z * Real.exp (δ * scoreSize p X G z) ∂μ) := by
  have hg : energy δ f =ᵐ[μ] fun z => p z * Real.exp (δ * scoreSize p X G z) := by
    apply hm.ae_le
    filter_upwards [he,h.norm_eq hf he e] with z hz hx
    simp only [energy,expCost,scoreSize,hz,hx,mul_div_assoc]
  exact ⟨h.positive,h.exponential.congr hg.symm,(integral_congr_ae hg).le⟩

theorem polynomial (e : OrthonormalBasis (Fin d) ℝ V) (hm : μ ≪ ν) {C : ℝ}
    (hb : ∀ᵐ z ∂μ, scoreSize p X G z ≤ C * (1 + ‖z.1‖^k + ‖z.2‖^k)) :
    RelativeBound μ f (phaseMoment (k/2)) C := by
  filter_upwards [hm.ae_le he,hm.ae_le (h.norm_eq hf he e),hb] with z hz hx hb'
  by_cases h0 : f z = 0
  · rw [h0,zero_mul]
    exact le_of_eq ((congrArg norm (zero_derivative hf.nonneg h0)).trans norm_zero)
  have hpos := (hf.nonneg z).lt_of_ne (Ne.symm h0)
  rw [← div_le_iff₀' hpos,hz,hx,phaseMoment,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact hb'

end SobolevDatum

end
end JabinWang.JFA
