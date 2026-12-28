import JabinWang.ShiftedDivergence
import JabinWang.ExistencePenalty
import JabinWang.ExistenceResidual

/-!
# The mixed trial pays for all its additional quadratic costs
-/

namespace JabinWang
namespace Existence

open MeasureTheory Real Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

noncomputable section

variable {R p q w r t a b C : ℝ}

variable {N d : ℕ} {T s : ℝ}

namespace ShiftTrial

variable (D : ShiftTrial N d T)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (L : System d E) {K : ℝ}

theorem scoreCost_continuous : Continuous D.scoreCost :=
  (D.continuous.pow 2).add (continuous_finset_sum _ fun k _ =>
    (D.dx_continuous k.1 k.2).pow 2)

theorem shiftedCost_continuous : Continuous D.shiftedCost :=
  (continuous_iff_continuousAt.mpr (fun z =>
    (D.M.curvature_continuous (D.positive z).le).comp D.continuous.continuousAt)).mul
      D.scoreCost_continuous

theorem shiftedCost_integrable : Integrable D.shiftedCost (region N d T) :=
  (region_top D.shiftedCost_continuous.measurable
    D.shiftedCost_continuous.continuousOn).integrable le_top

theorem integrated_bound (hK : (L.production N T).Envelope K) (he : D.rate = shiftRate K) :
    (∫ z, L.generator D.u.val D.witness.toState z ∂region N d T) +
      ((∫ z, D.witness.H z * D.h.a z.1 ∂region N d T) +
       (∫ z, (L.production N T).value D.witness.toState z * D.h.tail z.1 ∂region N d T)) +
      shiftFactor K T L.σ * (∫ z, D.shiftedCost z ∂region N d T) ≤
    ∫ z, D.temporal z ∂region N d T := by
  let v := D.witness
  let g z := L.generator D.u.val v.toState z +
    (v.H z * D.h.a z.1 + (L.production N T).value v.toState z * D.h.tail z.1) +
    shiftFactor K T L.σ * D.shiftedCost z
  have hg := (L.generator_integrand D.u.moving T).integrable v.toState
  have ha : Integrable (fun z => v.H z * D.h.a z.1) (region N d T) :=
    v.entropy.mul_of_top_left (D.h.weight _).bounded
  have hb : Integrable (fun z => (L.production N T).value v.toState z * D.h.tail z.1)
      (region N d T) :=
    ((L.production N T).integrable v.finite).mul_of_top_left (D.h.tail_weight _).bounded
  have hc := D.shiftedCost_integrable.const_mul (shiftFactor K T L.σ)
  have hi : Integrable g (region N d T) := (hg.add (ha.add hb)).add hc
  have ht := D.temporal_integrable
  erw [← integral_add ha hb,← integral_add hg (ha.add hb),← integral_const_mul,
    ← integral_add (hg.add (ha.add hb)) hc]
  change (∫ z, g z ∂region N d T) ≤ _
  rw [integral_prod _ hi,integral_prod _ ht]
  refine integral_mono_ae hi.integral_prod_left ht.integral_prod_left ?_
  filter_upwards [hi.prod_right_ae,ht.prod_right_ae,
    Measure.ae_ae_of_ae_prod (D.local_bound L hK he)] with s h₁ h₂ hs
  have hr := L.remainder_integrable (D.potential_joint s)
  refine (integral_mono_ae h₁ (h₂.add hr) hs).trans_eq ?_
  erw [integral_add h₂ hr,L.remainder_zero (D.potential_joint s),add_zero]

theorem balance (P : Initial N d) (hT : 0 ≤ T)
    (hK : (L.production N T).Envelope K) (he : D.rate = shiftRate K) :
    L.residual P D.u D.witness.toState +
      (L.production N T).penalty P.S D.h D.witness.toState +
      shiftFactor K T L.σ * (∫ z, D.shiftedCost z ∂region N d T) ≤
    ∑ i, D.M.c i * P.shifted (D.M.R i) := by
  rw [System.residual,Production.penalty_eq _ _ _ D.witness.finite]
  linarith only [D.integrated_bound L hK he,D.temporal_bound P hT]

end ShiftTrial

end

end Existence

end JabinWang
