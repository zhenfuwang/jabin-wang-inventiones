import JabinWang.MarginalIntegration
import JabinWang.JointProjection
import JabinWang.GradientUniqueness

/-!
# The weak gradient of a marginal

Lift a k-particle test to the full configuration. Differentiation in
an observed coordinate commutes with the projection, and Fubini
integrates the corresponding vector derivative over the remaining labels.
-/

namespace JabinWang
open MeasureTheory Set
open scoped RealInnerProductSpace

variable {N k d : ℕ} {X E : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem marginalDensity_test_integrable {p : (Fin N → X) → ℝ} (a : Fin k ↪ Fin N)
    (hp : Integrable p (Measure.pi fun _ => μ)) {φ : (Fin k → X) → ℝ} (hφ : BoundedObservable φ) :
    (∫ y, marginalDensity μ a p y * φ y ∂Measure.pi fun _ => μ) =
      ∫ x, p x * φ (x ∘ a) ∂Measure.pi fun _ => μ := by
  have hi := (hφ.comp (measurePreserving_projection μ a).measurable).weighted hp
  refine Eq.trans ?_ (integral_marginalDensity a hi)
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [marginalDensity, splitParticles_symm, integral_mul_const]

theorem JointPeriodicTest.observable {φ : (Fin k → Cell d) → ℝ} (h : JointPeriodicTest φ) :
    BoundedObservable φ := ⟨h.1.continuous.measurable, h.2.2⟩

/-- Each observed derivative is integrated over all unobserved variables. -/
noncomputable def marginalGradient (μ : Measure X) (a : Fin k ↪ Fin N)
    (w : Fin N → ℝ × (Fin N → X) → E) (i : Fin k) : ℝ × (Fin k → X) → E :=
  averageLabels μ a (w (a i))

variable [CompleteSpace E]

theorem averageLabels_inner {w : ℝ × (Fin N → X) → E} {s : ℝ}
    (a : Fin k ↪ Fin N) (hw : Integrable (fun x => w (s, x)) (Measure.pi fun _ => μ)) (e : E) :
    (fun y => ⟪averageLabels μ a w (s, y), e⟫) =ᵐ[Measure.pi fun _ => μ]
      marginalDensity μ a (fun x => ⟪w (s, x), e⟫) := by
  have hu := (measurePreserving_splitParticles μ a).symm
  have hi := (hu.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hw
  filter_upwards [hi.prod_right_ae] with y hy
  rw [real_inner_comm e, averageLabels]
  refine (integral_inner (𝕜 := ℝ) hy e).symm.trans ?_
  exact integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ e)

variable {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {s : ℝ}

theorem JointGradient.project (h : JointGradient ρ w e s)
    (hi : Integrable (ρ s) (Measure.pi fun _ => torusVolume d))
    (hw : ∀ i, Integrable (fun x => w i (s, x)) (Measure.pi fun _ => torusVolume d))
    (a : Fin k ↪ Fin N) :
    JointGradient (marginalFlow (torusVolume d) a ρ)
      (marginalGradient (torusVolume d) a w) e s := by
  intro i j φ hφ
  have he := h (a i) j _ (hφ.project a)
  change (∫ x, ρ s x * jointPartial (a i) j (fun z => φ (z ∘ a)) x
    ∂Measure.pi fun _ => torusVolume d) = _ at he
  simp_rw [hφ.project_partial a i j] at he
  have hu := (hw (a i)).inner_const (𝕜 := ℝ) (e j)
  rw [← marginalDensity_test_integrable a hi (partial_joint hφ i j).observable,
    ← marginalDensity_test_integrable a hu hφ.observable] at he
  refine he.trans (congrArg Neg.neg (integral_congr_ae ?_))
  exact (averageLabels_inner a (hw (a i)) (e j)).symm.mul (ae_eq_refl φ)

end JabinWang
