import JabinWang.InviscidFisherEndpoint
import JabinWang.InviscidSelection

/-!
# The full energy inequality at every selected time

The entropy is lower semicontinuous along each essential cluster.
Both the integrated divergence and the weighted Fisher term are
continuous through the last time. This preserves the coefficient in
(8), including its zero value.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {e : Fin d → E} {F : Cell d → E}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {f D : Cell d → ℝ}
  {K : Fin d → Cell d → ℝ} {τ t A L s : ℝ}

theorem EnergyPath.dissipation_at (h : EnergyPath ρ w f D τ t)
    (hp : ∀ u x, 0 ≤ ρ u x) (hmass : ∀ u ∈ Icc 0 t, (∫ x, ρ u x ∂jointVolume N d) = 1)
    (hs : s ∈ Icc 0 t) (ha : EssentialCluster ρ (ρ s) t s)
    (hτ : 0 ≤ τ) (hf : 0 < τ → FisherData ρ w t)
    (hF : BoundedDivergence F f e) (hm : Measurable D)
    (hb : ∀ x, |D x| ≤ L) (hz : D 0 = 0)
    (h0 : absoluteKL (jointVolume N d) (ρ 0) ≠ ∞) :
    FunctionDissipation ρ w f D τ s := by
  let m := jointVolume N d
  let μ := particleLaw m ρ
  let B := fun u => (absoluteKL m (ρ 0)).toReal - (∫ z, totalDiv f D z ∂μ u) -
    τ * (totalFisher ρ w u).toReal
  have ht := hs.1.trans hs.2
  have hi := totalDiv_integral h.toProbabilityData (right_mem_Icc.mpr ht) hF hm hb hz
  obtain ⟨hw, hfin⟩ := weighted_fisher h.toProbabilityData ht hτ hf
  have hc : ContinuousOn B (Icc 0 t) :=
    (continuousOn_const.sub (continuousOn_particleLaw_integral ht h.measurable hp hi.1)).sub hw
  have hform (u) (hu : u ∈ Icc 0 t) := absoluteKL_formula (ae_of_all _ (hp u)) (hmass u hu)
  have hlim : Integrable (fun x => ρ s x * Real.log (ρ s x)) m ∧
      logPairing m (ρ s) (ρ s) ≤ B s := by
    refine ha.entropy hs hc h.measurable.of_uncurry_left (hp s) (hmass s hs) ?_
    filter_upwards [h.dissipation, ae_restrict_mem measurableSet_Icc] with u hd hu
    have he := hd.real_bound h.toProbabilityData hu hτ hF hm hb hz h0
    refine ⟨hp u, hmass u hu, (hform u hu).1.mp (hd.finite h0).1, ?_⟩
    exact (hform u hu).2.symm.trans_le (le_sub_iff_add_le.mpr he)
  have hne := (hform s hs).1.mpr hlim.1
  have he := (totalDiv_integral h.toProbabilityData hs hF hm hb hz).2.1
  dsimp only [FunctionDissipation]
  rw [← EReal.coe_ennreal_toReal h0, ← EReal.coe_sub, ← EReal.coe_sub,
    ← EReal.coe_ennreal_toReal (ENNReal.add_ne_top.mpr ⟨hne, hfin s hs⟩), EReal.coe_le_coe_iff,
    ENNReal.toReal_add hne (hfin s hs), ENNReal.toReal_mul, ENNReal.toReal_ofReal hτ,
    sub_sub, ← he, (hform s hs).2]
  exact le_sub_iff_add_le.mp hlim.2

/-- The weak formulation on the chosen density with (8) and (15)
at every time, including both endpoints. -/
structure ClosedSolution (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (F : Cell d → E) (f : Cell d → ℝ) (K : Fin d → Cell d → ℝ)
    (D : Cell d → ℝ) (A L τ t : ℝ) : Prop extends WeakSolution ρ w e F f K D A τ t where
  nonneg : ∀ u x, 0 ≤ ρ u x
  mass : ∀ u ∈ Icc 0 t, (∫ x, ρ u x ∂jointVolume N d) = 1
  fisher : 0 < τ → FisherData ρ w t
  dissipation_all : ∀ s ∈ Icc 0 t, FunctionDissipation ρ w f D τ s
  energy : ∀ s ∈ Icc 0 t,
    absoluteKL (jointVolume N d) (ρ s) + ENNReal.ofReal τ * totalFisher ρ w s ≤
      absoluteKL (jointVolume N d) (ρ 0) + ENNReal.ofReal (N * s * (divergenceSize f + L))

theorem WeakSolution.closed (h : WeakSolution ρ w e F f K D A τ t)
    (hd : 0 < d) (ht : 0 < t) (hτ : 0 ≤ τ)
    (hF : BoundedDivergence F f e) (hk : EssentialKernel K D A L)
    (h0 : absoluteKL (jointVolume N d) (ρ 0) ≠ ∞)
    {v : ℝ → Cell d → ℝ} {B : ℝ → ℝ} (hc : ClosedTraces ρ q v t B) :
    ClosedSolution q w e F f K D A L τ t := by
  have hv := hc.version h.measurable
  have hq := h.congr hv
  have h0' : absoluteKL (jointVolume N d) (q 0) ≠ ∞ := by
    unfold absoluteKL jointVolume
    rw [← densityKL_congr hv.initial (ae_eq_refl _)]
    exact h0
  have hf := fun hpos => hq.fisher_closed hd ht hpos hF hk h0'
  obtain ⟨H, hH, hb⟩ := bounded_representative hd hk.div_nonneg hk.div_measurable
    hk.div_periodic hk.bound
  have hp := hq.toEnergyPath.congr_div hH.agree
  have ha (s) (hs : s ∈ Icc 0 t) := hp.dissipation_at hc.nonneg hc.mass hs
    ((hc.essential hs).congr hv.agree) hτ hf hF hH.measurable hb hH.zero h0'
  refine ⟨hq, hc.nonneg, hc.mass, hf, ?_, fun s hs =>
    (ha s hs).energy hq.toProbabilityData hs hτ hF hH.measurable hb hH.zero⟩
  intro s hs
  have hac : RelativeAC (particleLaw (jointVolume N d) q s) :=
    fun i l hil => relative_ae_particleLaw q s i l hil
  dsimp only [FunctionDissipation]
  rw [functionDivergence_congr hac hH.agree]
  exact ha s hs

end JabinWang.Inviscid
