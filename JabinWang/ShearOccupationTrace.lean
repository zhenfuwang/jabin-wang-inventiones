import JabinWang.ShearBarrierEnvelope
import JabinWang.ShearTransverseBudget

/-!
# Initial moments forced by transverse occupation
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

variable {a b r δ : ℝ}

/-- Any control of the occupation on one positive prefix yields an
initial moment. The full velocity need not be a shear. -/
theorem occupation_trace (hm : 0 < m) (hr : 0 ≤ r)
    (ha : 2*r+1 ≤ a) (hd : σ = 0 ∨ 2*(r+1) ≤ a ∧ 2*(r+1) ≤ m)
    (he : Orthonormal ℝ e) (hF : TransverseField F e A) (hk : TransverseKernel κ K B)
    (hp : ProbabilityData ρ T) (h : CompactParticleEquation ρ e F κ σ T)
    (hs : 0 < s) (hst : s ≤ T) (hi : Occupation ρ s a) :
    InitialMoment (ρ 0) (2*r) := by
  let C := A+B+s⁻¹
  have hc := add_nonneg (add_nonneg hF.nonneg hk.nonneg) (inv_pos.mpr hs).le
  obtain ⟨D,hD⟩ := barrier_upper_power hc hr ha hd
  let μ := particleLaw (base N m) ρ s
  haveI : IsFiniteMeasure μ := hp.spacetime_finite hst
  have h₀ : Measurable (ρ 0) := hp.measurable.of_uncurry_left
  intro i
  refine (barrier_fatou hm hr (observe i).continuous.measurable
    ((observe_preserving m i).quasiMeasurePreserving.ae (radius_regular hm))
    h₀ hp.initial.1 (B := ∫ z, D * power a (observe i z.2) ∂μ) ?_).1
  intro δ hδ
  have hu := barrier_test m hδ.1 r
  refine ⟨pairing_integrable (integrable_of_integral_eq_one hp.initial.2) i hu,?_⟩
  have hb := (absolute_budget he hF hk hp h hs hst i hu
    (fun _ => (barrier_pos hδ.1 _ _).le)).2
  have hj := upper_continuous |σ| C hu
  rw [site_moment h₀ hp.initial.1 i hu,visit_integral ρ s i hj.measurable] at hb
  refine hb.trans (integral_mono_ae
    (continuous_particle_integrable (hj.comp (readSite_continuous m i)))
    ((hi i).const_mul D) ?_)
  filter_upwards [observe_ae ρ s i (radius_regular hm)] with z hz
  exact hD δ hδ.1 _ hz.1 hz.2

end Shear

end

end JabinWang
