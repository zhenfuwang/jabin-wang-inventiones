import JabinWang.ParticleSlice
import JabinWang.WeightedTests

/-!
# The joint weak gradient on particle slices

The density gradient pairs with smooth periodic configuration tests
under the unweighted cell measure. On almost every time slice its
vanishing on the vacuum allows division by the density. This gives
the corresponding score identity under the weighted particle law.
-/

namespace JabinWang
open MeasureTheory Set
open scoped RealInnerProductSpace

variable {N d : ℕ} {ρ : ℝ → (Fin N → Cell d) → ℝ} {s t : ℝ}

/-- Evaluate a scalar integral on a particle slice by inserting its
density into the spatial integral. -/
theorem integral_particleSlice (hm : Measurable (ρ s)) (hp : ∀ x, 0 ≤ ρ s x)
    (g : ℝ × (Fin N → Cell d) → ℝ) :
    (∫ z, g z ∂particleSlice ρ s) =
      ∫ x, ρ s x * g (s, x) ∂Measure.pi fun _ => torusVolume d := by
  unfold particleSlice
  rw [(measurableEmbedding_prodMk_left s).integral_map,
    integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _), smul_eq_mul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}

/-- The unweighted weak gradient identity on one spatial slice for all
smooth periodic tests of the full configuration. -/
def JointGradient (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E) (s : ℝ) : Prop :=
  ∀ (i : Fin N) (j : Fin d) φ, JointPeriodicTest φ →
    (∫ x, ρ s x * fderiv ℝ φ x (Pi.single i (Pi.single j 1))
      ∂Measure.pi fun _ => torusVolume d) =
    -(∫ x, ⟪w i (s, x), e j⟫ * φ x ∂Measure.pi fun _ => torusVolume d)

/-- The vacuum condition in the Fisher estimate holds for almost every
spatial configuration at almost every time. -/
theorem vacuum_on_slices
    (hgradient : ∀ᵐ s ∂volume.restrict (Icc 0 t), FisherGradient ρ w e s) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ i, ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d),
      ρ s x = 0 → w i (s, x) = 0 := by
  refine ae_all_iff.mpr fun i => ae_of_ae_prefixes ?_
  filter_upwards [hgradient] with q hq
  rw [← restrict_Ioc_eq_restrict_Icc]
  exact Measure.ae_ae_of_ae_prod (hq.vacuum i)

/-- The joint density gradient determines the joint score at good
times, with the score extended by zero on the vacuum. -/
theorem jointScore_particleSlice (hm : Measurable (Function.uncurry ρ))
    (hp : ∀ q x, 0 ≤ ρ q x)
    (hgradient : ∀ᵐ s ∂volume.restrict (Icc 0 t), FisherGradient ρ w e s)
    (hjoint : ∀ᵐ s ∂volume.restrict (Icc 0 t), JointGradient ρ w e s) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), JointScore (particleSlice ρ s) (densityScore ρ w) e := by
  filter_upwards [hjoint, vacuum_on_slices hgradient] with s hs hv
  intro i j φ hφ
  rw [integral_particleSlice hm.of_uncurry_left (hp s),
    integral_particleSlice hm.of_uncurry_left (hp s)]
  simp only
  rw [hs i j φ hφ]
  refine congrArg Neg.neg (integral_congr_ae ?_)
  filter_upwards [hv i] with x hx
  by_cases hz : ρ s x = 0
  · simp [hz, hx hz]
  · simp only [densityScore, real_inner_smul_left]
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]

end JabinWang
