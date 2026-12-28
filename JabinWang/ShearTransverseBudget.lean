import JabinWang.ShearTransverseEnvelope
import JabinWang.CutoffSourceBounds

/-!
# Occupation inequalities on every positive prefix
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Concentration EnergyTest
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear

open Green

variable {m N : ℕ} {T σ θ s t A B C D : ℝ} {g u : Cell m → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {F H : Cell (m+1) → E} {f : Cell (m+1) → ℝ}
  {κ τ : KernelDistribution (m+1)} {K : Fin m → Cell (m+1) → ℝ}
  {p : State N m → ℝ} {ρ : ℝ → State N m → ℝ} {w : Fin N → Slab N m → E}
  {η : ℝ → ℝ} {μ : Measure (Slab N m)}

theorem absolute_budget (he : Orthonormal ℝ e)
    (hF : TransverseField F e A) (hk : TransverseKernel κ K B)
    (hp : ProbabilityData ρ T) (h : CompactParticleEquation ρ e F κ σ T)
    (hs : 0 < s) (hst : s ≤ T)
    (i : Fin N) (hu : PeriodicTest u) (hn : ∀ y, 0 ≤ u y) :
    let C := A+B+s⁻¹
    (∫ y, lower σ C u y ∂visit ρ s i) ≤ (∫ y, u y ∂site i (ρ 0)) ∧
    (∫ y, u y ∂site i (ρ 0)) ≤ (∫ y, upper |σ| C u y ∂visit ρ s i) := by
  intro C
  let μ := particleLaw (base N m) ρ s
  let φ := fun z => u (readSite i z)
  let v := observedGenerator e F K σ i u
  haveI : IsFiniteMeasure μ := hp.spacetime_finite hst
  have hsrc := (observed_source he hk hp h i hu).shorten hst
  have he' := observed_absolute hF hk σ hs i hn ρ
  have hi : Integrable (fun z => upper |σ| C u (readSite i z)) μ :=
    continuous_particle_integrable ((upper_continuous |σ| C hu).comp (readSite_continuous m i))
  have hj : Integrable (fun z => lower σ C u (readSite i z)) μ :=
    continuous_particle_integrable ((lower_continuous σ C hu).comp (readSite_continuous m i))
  have hv : Integrable v μ := hi.mono' (hsrc.measurable_source hs) <|
    he'.mono fun z hz => (le_add_of_nonneg_right (mul_nonneg (inv_pos.mpr hs).le
      (hn (readSite i z)))).trans hz.2
  have hq : ProbabilityData ρ s := ⟨hp.measurable,hp.initial,
    ae_mono (Measure.restrict_mono (Icc_subset_Icc_right hst) le_rfl) hp.probability⟩
  have hφ : MovingConfiguration φ :=
    ⟨(lift_test hu i).1.comp contDiff_snd,fun _ => (lift_test hu i).2.1⟩
  have hf : Integrable φ μ := continuous_particle_integrable hφ.smooth.continuous
  obtain ⟨h₁,h₂⟩ := hsrc.initial_bounds hq hs hφ (fun _ => hn _) hv
  rw [site_moment hp.measurable.of_uncurry_left hp.initial.1 i hu,
    visit_integral ρ s i (lower_continuous σ C hu).measurable,
    visit_integral ρ s i (upper_continuous |σ| C hu).measurable]
  constructor
  · have hl := integral_mono_ae hj hv.neg (he'.mono fun _ hz => hz.1)
    simp only [Pi.neg_apply,integral_neg] at hl
    exact hl.trans h₁
  have hh := integral_mono_ae (hv.abs.add (hf.const_mul s⁻¹)) hi (he'.mono fun _ hz => hz.2)
  simp only [Pi.add_apply] at hh
  rw [integral_add hv.abs (hf.const_mul s⁻¹),integral_const_mul] at hh
  exact h₂.trans hh

theorem transverse_budget (he : Orthonormal ℝ e)
    (hF : TransverseField F e A) (hk : TransverseKernel κ K B)
    (hp : ProbabilityData ρ T) (h : CompactParticleEquation ρ e F κ σ T)
    (hσ : 0 ≤ σ) (hs : 0 < s) (hst : s ≤ T)
    (i : Fin N) (hu : PeriodicTest u) (hn : ∀ y, 0 ≤ u y) :
    let C := A+B+s⁻¹
    (∫ y, lower σ C u y ∂visit ρ s i) ≤ (∫ y, u y ∂site i (ρ 0)) ∧
    (∫ y, u y ∂site i (ρ 0)) ≤ (∫ y, upper σ C u y ∂visit ρ s i) := by
  simpa only [abs_of_nonneg hσ] using absolute_budget he hF hk hp h hs hst i hu hn

end Shear

end

end JabinWang
