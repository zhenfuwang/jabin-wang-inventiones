import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Transport plans on a bounded metric space

Use the infimum of the p-th moments of the distance over all
couplings. For probability measures and p ≥ 1 its p-th root is
the Wasserstein distance in Remark 5. All costs are extended
nonnegative reals, including before finiteness is proved.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- The two marginal constraints on a transport plan. -/
structure IsTransportPlan (μ ν : Measure X) (π : Measure (X × X)) : Prop where
  first : π.map Prod.fst = μ
  second : π.map Prod.snd = ν

/-- Couple two finite measures of equal mass, including the zero case. -/
noncomputable def independentPlan (μ ν : Measure X) : Measure (X × X) :=
  (μ univ)⁻¹ • μ.prod ν

variable {μ ν : Measure X} {π γ : Measure (X × X)}

theorem IsTransportPlan.mass (h : IsTransportPlan μ ν π) : π univ = μ univ := by
  rw [← h.first, Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]

theorem isTransportPlan_independent [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ univ = ν univ) : IsTransportPlan μ ν (independentPlan μ ν) := by
  by_cases hz : μ univ = 0
  · have hu := Measure.measure_univ_eq_zero.mp hz
    have hv := Measure.measure_univ_eq_zero.mp (h.symm.trans hz)
    subst μ ν
    constructor <;> simp [independentPlan]
  have hi := ENNReal.inv_mul_cancel hz (measure_ne_top μ univ)
  constructor
  · rw [independentPlan, Measure.map_smul, Measure.map_fst_prod, ← h, smul_smul, hi, one_smul]
  · rw [independentPlan, Measure.map_smul, Measure.map_snd_prod, smul_smul, hi, one_smul]

/-- Keep the common mass on the diagonal. -/
noncomputable def diagonalPlan (τ : Measure X) : Measure (X × X) :=
  τ.map (fun x => (x, x))

theorem isTransportPlan_diagonal (μ : Measure X) : IsTransportPlan μ μ (diagonalPlan μ) := by
  have hm : Measurable (fun x : X => (x, x)) := measurable_id.prodMk measurable_id
  constructor
  · rw [diagonalPlan, Measure.map_map measurable_fst hm]
    exact Measure.map_id
  · rw [diagonalPlan, Measure.map_map measurable_snd hm]
    exact Measure.map_id

theorem IsTransportPlan.add {μ' ν' : Measure X} (h : IsTransportPlan μ ν π)
    (h' : IsTransportPlan μ' ν' γ) : IsTransportPlan (μ + μ') (ν + ν') (π + γ) :=
  ⟨by rw [Measure.map_add _ _ measurable_fst, h.first, h'.first],
    by rw [Measure.map_add _ _ measurable_snd, h.second, h'.second]⟩

variable [PseudoEMetricSpace X]

noncomputable def transportMoment (p : ℝ) (π : Measure (X × X)) : ℝ≥0∞ :=
  ∫⁻ z, edist z.1 z.2 ^ p ∂π

noncomputable def wasserstein (p : ℝ) (μ ν : Measure X) : ℝ≥0∞ :=
  (⨅ π : Measure (X × X), ⨅ _ : IsTransportPlan μ ν π, transportMoment p π) ^ (1 / p)

variable {p : ℝ} {D : ℝ≥0∞}

theorem IsTransportPlan.wasserstein_le (h : IsTransportPlan μ ν π) (hp : 0 < p) :
    wasserstein p μ ν ≤ transportMoment p π ^ (1 / p) :=
  ENNReal.rpow_le_rpow (iInf₂_le π h) (by positivity)

theorem transportMoment_le (π : Measure (X × X)) (hp : 0 < p)
    (hd : ∀ x y : X, edist x y ≤ D) :
    transportMoment p π ≤ D ^ p * π univ := by
  rw [← lintegral_const]
  exact lintegral_mono fun z => ENNReal.rpow_le_rpow (hd z.1 z.2) hp.le

variable [OpensMeasurableSpace X] [SecondCountableTopology X]

theorem diagonalPlan_moment (μ : Measure X) (hp : 0 < p) :
    transportMoment p (diagonalPlan μ) = 0 := by
  have hm : Measurable (fun x : X => (x, x)) := measurable_id.prodMk measurable_id
  have hc : Measurable (fun z : X × X => edist z.1 z.2 ^ p) :=
    (measurable_fst.edist measurable_snd).pow_const _
  rw [transportMoment, diagonalPlan, lintegral_map hc hm]
  simp [ENNReal.zero_rpow_of_pos hp]

/-- All transport cost comes from the uncoupled mass. -/
theorem wasserstein_common_le (τ : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ univ = ν univ) (hp : 0 < p) (hd : ∀ x y : X, edist x y ≤ D) :
    wasserstein p (τ + μ) (τ + ν) ≤ D * (μ univ) ^ (1 / p) := by
  have hi := isTransportPlan_independent h
  have ha := (isTransportPlan_diagonal τ).add hi
  have hb : transportMoment p (diagonalPlan τ + independentPlan μ ν) ≤ D ^ p * μ univ := by
    rw [transportMoment, lintegral_add_measure]
    rw [← transportMoment, diagonalPlan_moment _ hp, zero_add, ← hi.mass]
    exact transportMoment_le _ hp hd
  refine (ha.wasserstein_le hp).trans ((ENNReal.rpow_le_rpow hb (by positivity : 0 ≤ 1 / p)).trans_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / p), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one]

theorem wasserstein_self (μ : Measure X) (hp : 0 < p) : wasserstein p μ μ = 0 := by
  refine le_bot_iff.mp ?_
  have h := (isTransportPlan_diagonal μ).wasserstein_le hp
  rw [diagonalPlan_moment μ hp, ENNReal.zero_rpow_of_pos (by positivity : 0 < 1 / p)] at h
  exact h

end JabinWang
