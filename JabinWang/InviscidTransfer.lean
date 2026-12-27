import JabinWang.InviscidReference
import JabinWang.InviscidKL

/-!
# Transferring the reference equation to the particle law

No regularity of a marginal is needed here. Absolute continuity of the
particle law on each prefix suffices to lift the null set in the
one-particle equation simultaneously to every coordinate.
-/

namespace JabinWang.Inviscid
open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {e : Fin d → E} {F : Cell d → E}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {f D : Cell d → ℝ} {K : Fin d → Cell d → ℝ}
  {r : ℝ → Cell d → ℝ} {g : ℝ → Fin d → Cell d → ℝ} {σ τ t s c L : ℝ}

theorem particleLaw_ae_cell (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (hs : s ∈ Icc 0 t) {P : ℝ × Cell d → Prop}
    (h : ∀ᵐ z ∂(volume.restrict (Icc 0 t)).prod (torusVolume d), P z) :
    ∀ᵐ z ∂particleLaw (jointVolume N d) ρ s, ∀ i, P (timePosition i z) := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  let m := volume.restrict (Ioc (0 : ℝ) s)
  have ha : m ≪ volume.restrict (Icc 0 t) :=
    (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2))
      (le_refl _)).absolutelyContinuous
  apply ae_all_iff.mpr
  intro i
  have hπ : MeasurePreserving (timePosition i) (m.prod (jointVolume N d)) (m.prod (torusVolume d)) :=
    (MeasurePreserving.id m).prod (measurePreserving_eval (fun _ : Fin N => torusVolume d) i)
  exact hπ.quasiMeasurePreserving.ae ((ha.prod Measure.AbsolutelyContinuous.rfl).ae_le h)

theorem logSource_measurable (hF : BoundedDivergence F f e) (hk : IntegrableKernel K D)
    (hr : Measurable (Function.uncurry r))
    (hg : ∀ j, Measurable (fun z : ℝ × Cell d => g z.1 j z.2)) (σ : ℝ) :
    Measurable (logSource e F f K D σ r g) := by
  have hv := gradient_measurable e hg
  have hrow : Measurable (rowMean K D r g) := mean_row_measurable hk hr hg
  exact (((measurable_const.mul (hv.norm.measurable.pow_const 2)).sub
    ((hF.measurable.comp_measurable measurable_snd).inner hv).measurable).sub
      (hF.div_measurable.comp measurable_snd)).sub hrow

theorem Test.heat {φ : ℝ × Cell d → ℝ} (h : Test φ) (σ : ℝ) :
    Continuous (heatOperator σ φ) := by
  have hd : Continuous (timeDerivative φ) :=
    (h.smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have hl : Continuous (testLap φ) :=
    continuous_finset_sum _ fun j _ => ((h.derivative j).derivative j).smooth.continuous
  exact hd.sub (continuous_const.mul hl)

theorem rate_heat_congr {a b : ℝ × Cell d → ℝ}
    (hs : s ∈ Icc 0 t) (h : a =ᵐ[(volume.restrict (Icc 0 t)).prod (torusVolume d)] b) :
    evaluatedRate e F f K D σ τ a g =ᵐ[particleLaw (jointVolume N d) ρ s]
      evaluatedRate e F f K D σ τ b g := by
  filter_upwards [particleLaw_ae_cell ρ hs h] with z hz
  unfold evaluatedRate movingSum
  congr 1
  apply sum_congr rfl
  intro j _
  dsimp only
  rw [show a (z.1, z.2 j) = b (z.1, z.2 j) from hz j]

theorem EmpiricalSolution.smooth_log (h : EmpiricalSolution ρ w e F f K D τ t)
    (ht : 0 ≤ t) (hτ : 0 ≤ τ) (hσ : τ = 0 → σ = 0)
    (h0 : absoluteKL (jointVolume N d) (ρ 0) ≠ ∞) (he : Orthonormal ℝ e)
    (hF : BoundedDivergence F f e) (hk : IntegrableKernel K D)
    (hb : ∀ x, |D x| ≤ L) (hz : D 0 = 0) (hr : SmoothReference r t c) (hc : 0 < c)
    (heq : PointwiseReferenceEquation (functionKernel K) F f r e σ t) :
    Admissible ρ w e F f K D σ τ t
      (referenceFields e F f K D σ r (testGradient (safeLog c r))) := by
  have hu := safeLog_test hr hc
  have hv := h.smooth hτ hσ h0 he hF hk.divergence.measurable hb hz hu
  have ho (q : ℝ) (hq : q ∈ Icc 0 t) :
      observation ρ (Function.curry (safeLog c r)) q = observation ρ (logarithm r) q := by
    have he' : Function.curry (safeLog c r) q = logarithm r q := safeLog_eq hr hc hq
    unfold observation
    rw [he']
  refine hv.congr (ho 0 (left_mem_Icc.mpr ht))
    ((ae_restrict_mem measurableSet_Icc).mono fun s hs => ho s hs) ?_
  have hm : Measurable (logSource e F f K D σ r (testGradient (safeLog c r))) :=
    logSource_measurable hF hk hr.smooth.continuous.measurable
      (fun j => (hu.derivative j).smooth.continuous.measurable) σ
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  apply rate_heat_congr hs
  exact (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hu.heat σ).measurable hm)).mpr
    (smooth_log_source hr hc he hk heq)

end JabinWang.Inviscid
