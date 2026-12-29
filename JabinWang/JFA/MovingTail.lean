import JabinWang.JFA.FreeWeight
import JabinWang.JFA.UnboundedTest
import JabinWang.JFA.PairedTesting

/-!
# Propagating a nonnegative spatial weight with bounded derivatives

The bound spends half of the weak solution's dissipation. This gives
the correct extensive normalization for the diffusion mismatch even
when the Boltzmann entropy relative to volume can be negative.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ContDiff Topology
noncomputable section

variable {ι V Y : Type*} [Fintype ι]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] {μ : Measure (Phase V)} {X : Coordinates ι Y V}
  {W : Phase V → ℝ} {M L B β τ T t : ℝ} {b U : ℝ → Y → ι → V}

/-- Cost per site per unit time. -/
def travelCost (L M τ T : ℝ) := (L * (1+T)) * M + τ * (L * (1+T))^2 / 2

theorem cost_nonneg (hL : 0 ≤ L) (hM : 0 ≤ M) (hτ : 0 ≤ τ) (hT : 0 ≤ T) :
    0 ≤ travelCost L M τ T := by unfold travelCost; positivity

omit [MeasurableSpace V] in
theorem velocity_cost (hL : 0 ≤ L) (hτ : 0 ≤ τ) (hT : 0 ≤ T)
    {a : V} (ha : ‖a‖ ≤ M) (v : V) :
    L * (1+T) * ‖a - τ • v‖ ≤ travelCost L M τ T + τ * ‖v‖^2 / 2 := by
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity : 0 ≤ L*(1+T))).trans ?_
  rw [norm_smul,Real.norm_of_nonneg hτ,travelCost]
  nlinarith only [mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ L*(1+T)),
    mul_nonneg hτ (sq_nonneg (L*(1+T)-‖v‖))]

def traveling (X : Coordinates ι Y V) (W : Phase V → ℝ) (w : ℝ × Y) :=
  ∑ i, (W ∘ foot ∘ X.view i) w

omit [MeasurableSpace V] in
theorem traveling_initial (X : Coordinates ι Y V) (W : Phase V → ℝ) :
    (fun y => traveling X W (0,y)) = siteSum X.site W := by
  funext y
  simp [traveling,foot,Coordinates.view,Coordinates.site,siteSum]

namespace SmoothWeight
variable (h : SmoothWeight μ W L β)
include h

theorem traveling_smooth (X : Coordinates ι Y V) :
    ContDiff ℝ ∞ (traveling X W) :=
  ContDiff.sum (f := fun i => W ∘ foot ∘ X.view i)
    (fun i _ => h.smooth.comp (foot_smooth.comp (X.view i).contDiff))

theorem traveling_bound (hτ : 0 ≤ τ) {w : ℝ × Y} (hw : w.1 ∈ Icc 0 T)
    (ha : ∀ i, ‖b w.1 w.2 i‖ ≤ M) (X : Coordinates ι Y V) :
    ‖fderiv ℝ (traveling X W) w (X.velocity b U τ w)‖ ≤
      Fintype.card ι * travelCost L M τ T + fisher τ U w.1 w.2 / 2 := by
  have hs : ContDiff ℝ ∞ (W ∘ foot) := h.smooth.comp foot_smooth
  let F := fun i => (W ∘ foot) ∘ X.view i
  have hd (i : ι) : DifferentiableAt ℝ (F i) w :=
    (hs.comp (X.view i).contDiff).differentiable (by simp) w
  have hv (i : ι) : ‖fderiv ℝ (F i) w (X.velocity b U τ w)‖ ≤
      travelCost L M τ T + τ * ‖U w.1 w.2 i‖^2 / 2 := by
    unfold F
    rw [fderiv_comp _ (hs.differentiable (by simp) _) (X.view i).differentiableAt,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.fderiv,X.view_velocity]
    exact (h.motion (u := X.view i w) hw _).trans
      (velocity_cost h.constant hτ (hw.1.trans hw.2) (ha i) _)
  change ‖fderiv ℝ (fun w => ∑ i, F i w) w (X.velocity b U τ w)‖ ≤ _
  rw [fderiv_fun_sum (A := F) (fun i _ => hd i),ContinuousLinearMap.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => hv i)).trans_eq ?_)
  simp only [Finset.sum_add_distrib, Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Finset.sum_div,fisher,dissipation]

end SmoothWeight

variable [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y]
  [BorelSpace V] [FiniteDimensional ℝ V] {m : Measure Y} [SigmaFinite m] {p : ℝ → Y → ℝ}

omit [BorelSpace Y] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] in
theorem DensityPath.flow_const (hp : DensityPath m p T) (hT : 0 ≤ T) (c : ℝ) :
    (∫ _w, c ∂flow m p T) = T * c := by
  haveI := hp.finite
  rw [hp.integral (integrable_const c) hT,accumulated]
  have he : (∫ s in (0:ℝ)..T, ∫ _y, c ∂laws m p s) = ∫ _s in (0:ℝ)..T, c := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hT]
    intro s hs
    haveI : IsProbabilityMeasure (laws m p s) := (hp.density s hs).probability
    simp
  exact he.trans (by simp)

namespace KineticLaw

variable {D : Boundary Y} (h : KineticLaw X m p b U τ T D) (hp : Dissipates m p U τ T)
include h hp

omit [BorelSpace Y] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ V] in
theorem fisher_integrable (ht : t ∈ Icc 0 T) :
    Integrable (Function.uncurry (fisher τ U)) (flow m p t) :=
  (h.path.restrict ht.2).of_nonneg
    (Finset.measurable_sum (f := fun j (w : ℝ × Y) => τ * ‖U w.1 w.2 j‖ ^ 2)
      Finset.univ (fun j _ => ((h.measurable j).norm.pow_const 2).const_mul _))
    (fun w => dissipation_nonneg hp.nonneg (U w.1) w.2) ht.1 (hp.fisher.restrict ht)

theorem moving_bound (hW : SmoothWeight μ W L β) (hF : D.Glued (traveling X W))
    (hb : ∀ s ∈ Icc 0 T, ∀ y i, ‖b s y i‖ ≤ M)
    (hi : Integrable (siteSum X.site W) (laws m p 0)) (ht : t ∈ Icc 0 T) :
    Integrable (fun y => traveling X W (t,y)) (laws m p t) ∧
      pairing m p (traveling X W) t ≤
        (∫ y, siteSum X.site W y ∂laws m p 0) +
        t * (Fintype.card ι * travelCost L M τ T) +
        accumulated (laws m p) (fisher τ U) t / 2 := by
  haveI := (h.path.restrict ht.2).finite
  let C := Fintype.card ι * travelCost L M τ T
  have hf := h.fisher_integrable hp ht
  have hu := h.transport.propagate h.path h.velocity_measurable ht (hW.traveling_smooth X) hF
    (fun _ => Finset.sum_nonneg fun _ _ => hW.nonneg _) (by rwa [traveling_initial])
    ((integrable_const C).add (hf.div_const 2))
    ((flow_time m p t).mono fun w hw =>
      hW.traveling_bound hp.nonneg (Icc_subset_Icc_right ht.2 hw)
        (hb _ (Icc_subset_Icc_right ht.2 hw) _) X)
  refine ⟨hu.1,hu.2.trans_eq ?_⟩
  rw [pairing,traveling_initial,integral_add' (integrable_const C) (hf.div_const 2),
    (h.path.restrict ht.2).flow_const ht.1,integral_div,(h.path.restrict ht.2).integral hf ht.1,
    ← add_assoc]
  rfl

end KineticLaw
end
end JabinWang.JFA
