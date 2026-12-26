import JabinWang.MaterialClosure
import JabinWang.ParticleSquare

/-!
# Logarithmic testing with finite spatial powers

A common periodic envelope controls the material time derivative and
the Hessian. Its square has a bounded cell L^(d+1) norm. This bound
is only used for convergence and does not enter the entropy constant.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped Topology

variable {d N : ℕ} {H : ℝ × Cell d → ℝ} {M : ℝ}

/-- A measurable periodic envelope with a single uniform spatial power. -/
structure PowerEnvelope (H : ℝ × Cell d → ℝ) (M : ℝ) : Prop where
  measurable : Measurable H
  periodic : SpacePeriodic H
  power : ∀ᵐ s ∂volume, CellLp (fun x => H (s, x) ^ 2) M

theorem PowerEnvelope.locallyIntegrable (h : PowerEnvelope H M) :
    LocallyIntegrable H (cellTimeVolume d) := by
  apply h.periodic.locallyIntegrable
  intro a b
  have hi : Integrable (fun z => H z ^ 2) ((volume.restrict (Icc a b)).prod (torusVolume d)) := by
    refine (integrable_prod_iff (h.measurable.pow_const 2).aestronglyMeasurable).mpr
      ⟨(ae_restrict_of_ae h.power).mono fun _ hs => hs.first.1, ?_⟩
    refine (integrable_const M).mono'
      (h.measurable.pow_const 2).norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae h.power] with s hs
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hs.first.2
  exact SquareBound.integrable ⟨hi, le_rfl⟩ h.measurable

/-- All measurable fields bounded by an affine function of the envelope. -/
def affineClass (H : ℝ × Cell d → ℝ) (h : LocallyIntegrable H (cellTimeVolume d)) :
    DerivativeClass d where
  holds f := Measurable f ∧ ∃ A B : ℝ, ∀ᵐ z ∂cellTimeVolume d, |f z| ≤ A * |H z| + B
  measurable hf := hf.1
  locallyIntegrable := by
    rintro f ⟨hm, A, B, hb⟩
    have hn : LocallyIntegrable (fun z => ‖H z‖) (cellTimeVolume d) := fun z => (h z).norm
    refine ((hn.smul A).add (locallyIntegrable_const B)).mono hm.aestronglyMeasurable ?_
    filter_upwards [hb] with z hz
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
    exact hz.trans (le_abs_self _)
  div := by
    rintro f g c ⟨hm, A, B, hb⟩ hg hc hlo
    refine ⟨hm.div hg, A / c, B / c, ?_⟩
    filter_upwards [hb] with z hz
    rw [abs_div, abs_of_pos (hc.trans_le (hlo z))]
    exact ((div_le_div_of_nonneg_left (abs_nonneg _) hc (hlo z)).trans
      (div_le_div_of_nonneg_right hz hc.le)).trans_eq (by ring)
  sub := by
    rintro f g D ⟨hm, A, B, hb⟩ hg hd
    refine ⟨hm.sub hg, A, B + D, ?_⟩
    filter_upwards [hb] with z hz
    exact (abs_sub _ _).trans ((add_le_add hz (hd z)).trans_eq (add_assoc _ _ _))

theorem affineClass_approximable {ν : Measure (ℝ × Cell d)} [IsFiniteMeasure ν]
    {C : ℝ} {h : ℕ → ℝ} (hL : LocallyIntegrable H (cellTimeVolume d))
    (hac : ν ≪ cellTimeVolume d) (hH : ShiftSquare ν id H C)
    (hh : ∀ n, h n ∈ Ioc 0 1) (htend : Tendsto h atTop (𝓝 0)) :
    (affineClass H hL).Approximable ν h := by
  intro f hf
  have hm := (affineClass H hL).measurable hf
  have hl := (affineClass H hL).locallyIntegrable hf
  obtain ⟨_, A, B, hb⟩ := hf
  obtain ⟨D, hd⟩ := hH.of_le (A := A) (B := B) measurable_id hm (fun y =>
    hac.ae_le ((measurePreserving_add_right (cellTimeVolume d) y).quasiMeasurePreserving.ae hb))
  refine ⟨hd.time_limit hac hm hl (fun n => (hh n).1) htend, fun n => ?_⟩
  exact (hd.time hm (hh n).1).smooth_limit measurable_id (fun h => hac.ae_le h)
    (timeAverage_measurable hm _) (timeAverage_locallyIntegrable hm hl (hh n).1)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {t : ℝ} {h : ℕ → ℝ}

/-- The particle equation supplies the score. No power integrability of
the particle density is assumed. -/
theorem PowerEnvelope.approximable (hH : PowerEnvelope H M)
    (hh : ∀ n, h n ∈ Ioc 0 1) (htend : Tendsto h atTop (𝓝 0))
    (ht : 0 ≤ t) (hm : Measurable (Function.uncurry ρ)) (hp : ∀ s x, 0 ≤ ρ s x)
    (hmass : ∀ s ∈ Icc 0 t, (∫ x, ρ s x ∂Measure.pi fun _ => torusVolume d) = 1)
    (i : Fin N)
    (hi : Integrable (w i) (particleLaw (Measure.pi fun _ => torusVolume d) ρ t))
    (hs : ∀ᵐ s ∂volume.restrict (Icc 0 t), JointScore (particleSlice ρ s) w e) :
    (affineClass H hH.locallyIntegrable).Approximable
      ((particleLaw (Measure.pi fun _ => torusVolume d) ρ t).map (timePosition i)) h := by
  haveI := particleLaw_finite hm hp hmass
  obtain ⟨C, hC⟩ := particle_shiftSquare ht hm hp hmass i hi hs hH.measurable hH.power
  exact affineClass_approximable _ (timePosition_ac ρ t i) hC hh htend

end JabinWang
