import JabinWang.RelativePosition
import JabinWang.RelativeScore
import JabinWang.JointGradient

/-!
# Integrating relative-position tests in time

A bounded periodic test and its derivative preserve integrability of the
two scalar weights. Fubini therefore transfers the relative-coordinate
identity on almost every slice to the particle law on each initial interval.
-/

namespace JabinWang
open MeasureTheory Set

variable {N d : ℕ} {ρ : ℝ → (Fin N → Cell d) → ℝ} {s t : ℝ}

/-- Disintegrate the space-time integral of an integrable scalar function
over the fixed-time particle laws. -/
theorem integral_particleLaw_slices (hm : Measurable (Function.uncurry ρ))
    (hp : ∀ q x, 0 ≤ ρ q x) {g : ℝ × (Fin N → Cell d) → ℝ}
    (hi : Integrable g (particleLaw (Measure.pi fun _ => torusVolume d) ρ s)) :
    (∫ z, g z ∂particleLaw (Measure.pi fun _ => torusVolume d) ρ s) =
      ∫ q in Ioc 0 s, (∫ z, g z ∂particleSlice ρ q) := by
  have hρ : Measurable (fun z : ℝ × (Fin N → Cell d) => ρ z.1 z.2) := hm
  have h := (integrable_withDensity_iff_integrable_smul' hρ.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hi
  rw [particleLaw, integral_withDensity_eq_integral_toReal_smul hρ.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), integral_prod _ h]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  simpa only [ENNReal.toReal_ofReal (hp _ _), smul_eq_mul] using
    (integral_particleSlice hm.of_uncurry_left (hp q) g).symm

/-- Relative-coordinate integration by parts on any initial time interval. -/
theorem relativeCoordinate_time {i l : Fin N} {j : Fin d}
    {b H : ℝ × (Fin N → Cell d) → ℝ}
    (hm : Measurable (Function.uncurry ρ)) (hp : ∀ q x, 0 ≤ ρ q x)
    (hs : s ∈ Icc 0 t)
    (hb : Integrable b (particleLaw (Measure.pi fun _ => torusVolume d) ρ s))
    (hH : Integrable H (particleLaw (Measure.pi fun _ => torusVolume d) ρ s))
    (h : ∀ᵐ q ∂volume.restrict (Icc 0 t), RelativeCoordinate (particleSlice ρ q) i l j b H) :
    RelativeCoordinate (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) i l j b H := by
  intro ψ hψ
  let π := fun z : ℝ × (Fin N → Cell d) => z.2 i - z.2 l
  have hπ : Measurable π := by unfold π; fun_prop
  have htest {φ : Cell d → ℝ} (hφ : PeriodicTest φ) :
      MemLp (fun z => φ (π z)) ⊤ (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) := by
    obtain ⟨C, hC⟩ := hφ.bounded
    exact memLp_top_of_bound (hφ.1.continuous.measurable.comp hπ).aestronglyMeasurable C
      (ae_of_all _ fun z => hC (π z))
  have hb' : Integrable (fun z => b z * cellPartial j ψ (π z))
      (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) :=
    hb.mul_of_top_left (htest (hψ.partial j))
  have hH' : Integrable (fun z => H z * ψ (π z))
      (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) :=
    hH.mul_of_top_left (htest hψ)
  rw [integral_particleLaw_slices hm hp hb', integral_particleLaw_slices hm hp hH',
    ← integral_neg]
  have hsub : Ioc 0 s ⊆ Icc 0 t := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h] with q hq
  exact hq ψ hψ

end JabinWang
