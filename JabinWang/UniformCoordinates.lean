import JabinWang.LawProjection
import JabinWang.PeriodicOneSite
import JabinWang.LocalMollification

/-!
# One-particle projections of space-time laws with uniform marginals
-/

namespace JabinWang

open MeasureTheory Set Existence Filter
open scoped ENNReal RealInnerProductSpace Topology

variable {N d : ℕ} {κ τ : KernelDistribution d} {ρ : ℝ → Config N d → ℝ}
  {p : Config N d → ℝ} {T s σ : ℝ} {φ : SpaceTime N d → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f : Cell d → ℝ} {e : Fin d → E} {w : Fin N → SpaceTime N d → E}

/-- Every one-particle projection is uniform at almost every time. -/
def UniformCoordinates (ρ : ℝ → Config N d → ℝ) (T : ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ a : Fin 1 ↪ Fin N,
    marginalDensity (torusVolume d) a (ρ t) =ᵐ[base 1 d] fun _ => 1

theorem UniformCoordinates.restrict (h : UniformCoordinates ρ T) (hs : s ≤ T) :
    UniformCoordinates ρ s :=
  ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs) h

theorem UniformCoordinates.projection (h : UniformCoordinates ρ s)
    (hs : 0 ≤ s) (hm : Measurable (Function.uncurry ρ)) (hp : ∀ t x, 0 ≤ ρ t x)
    (hn : ∀ t ∈ Icc 0 s, (∫ x, ρ t x ∂base N d) = 1) (i : Fin N) :
    MeasurePreserving (fun z : SpaceTime N d => z.2 i) (particleLaw (base N d) ρ s)
      (ENNReal.ofReal s • torusVolume d) := by
  haveI := particleLaw_finite hm hp hn
  haveI : IsFiniteMeasure (ENNReal.ofReal s • torusVolume d) := ⟨by simp⟩
  have hi : Measurable (fun z : SpaceTime N d => z.2 i) := by fun_prop
  let a : Fin 1 ↪ Fin N := ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩
  refine preserving_of_observables hi (fun g hg => ?_)
  have he : (∫ x, g (x default) ∂base 1 d) = ∫ y, g y ∂torusVolume d :=
    (measurePreserving_piUnique (fun _ : Fin 1 => torusVolume d)).integral_comp' g
  rw [(particleLaw_integral hs hm hp ((hg.comp hi).integrable _)).1,
    integral_smul_measure, ENNReal.toReal_ofReal hs, ← he]
  refine Eq.trans (intervalIntegral.integral_congr_ae_restrict
    (g := fun _ => ∫ x, g (x default) ∂base 1 d) ?_) (by simp)
  rw [uIoc_of_le hs,restrict_Ioc_eq_restrict_Icc]
  filter_upwards [h,ae_restrict_mem measurableSet_Icc] with t ht ht'
  refine (marginalDensity_test a (hn t ht') (hg.comp (measurable_pi_apply default))).symm.trans ?_
  refine integral_congr_ae ?_
  filter_upwards [ht a] with y hy
  simp only [hy,one_mul]

theorem LpApproximation.pullback_scaled {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {c : ℝ≥0∞} {g : ℕ → Y → ℝ} {f : Y → ℝ} {π : X → Y}
    (h : LpApproximation ν 1 g f) (hc : c ≠ ∞) (hm : MeasurePreserving π μ (c • ν)) :
    LpApproximation μ 1 (fun n => g n ∘ π) (f ∘ π) := by
  have hu (n) := (h.terms n).smul_measure hc
  have hv := h.limit.smul_measure hc
  refine ⟨fun n => (hu n).comp_measurePreserving hm, hv.comp_measurePreserving hm, ?_⟩
  have ht := ENNReal.Tendsto.const_mul h.converges (Or.inr hc)
  rw [mul_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  change c * eLpNorm (g n - f) 1 ν = eLpNorm ((g n - f) ∘ π) 1 μ
  rw [eLpNorm_comp_measurePreserving ((hu n).sub hv).1 hm,
    eLpNorm_smul_measure_of_ne_top (by simp)]
  simp

end JabinWang
