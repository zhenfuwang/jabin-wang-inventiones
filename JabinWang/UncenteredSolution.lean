import JabinWang.ParticleEquations
import JabinWang.ExternalCurrent
import JabinWang.JointFisher

/-!
# Entropy solutions before choosing a reference law

The empirical potentials specify the distributional convention for the
singular products in (6) and (8). All spatial derivatives of the joint
density are tested on the full configuration. Neither the reference
density nor any of its derivatives enters the particle assumptions.
-/

namespace JabinWang
open MeasureTheory Set
open scoped RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Definition 2 with a fixed pair of bounded potentials. The matrix acts
on the derivative of the weighted test gradient. The vector potential
also determines the empirical divergence in (8). -/
structure UncenteredEntropySolution (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (F : Cell d → E) (f : Cell d → ℝ)
    (W : Fin d → Fin d → Cell d → ℝ) (U : Fin d → Cell d → ℝ) (σN t : ℝ) : Prop where
  measurable : Measurable (Function.uncurry ρ)
  nonneg : ∀ s x, 0 ≤ ρ s x
  mass : ∀ s ∈ Icc 0 t, (∫ x, ρ s x ∂Measure.pi fun _ => torusVolume d) = 1
  initial : Integrable (fun x => ρ 0 x * Real.log (ρ 0 x)) (Measure.pi fun _ => torusVolume d)
  entropy : ∀ᵐ s ∂volume.restrict (Icc 0 t),
    Integrable (fun x => ρ s x * Real.log (ρ s x)) (Measure.pi fun _ => torusVolume d)
  gradient : ∀ᵐ s ∂volume.restrict (Icc 0 t), JointGradient ρ w e s
  fisher : ∀ᵐ s ∂volume.restrict (Icc 0 t), FisherData ρ w s
  current : ExternalCurrent ρ F e t
  joint : JointLiouvilleEquation ρ (uncenteredConfiguration ρ w e F W U) σN t
  moving : MovingParticleEquation ρ w e F W U σN t
  dissipation : ∀ᵐ s ∂volume.restrict (Icc 0 t),
    let m := Measure.pi (fun _ : Fin N => torusVolume d)
    logPairing m (ρ s) (ρ s) + σN * (∑ i, ∫ z, ‖w i z‖ ^ 2 / ρ z.1 z.2
      ∂(volume.restrict (Ioc 0 s)).prod m) ≤
    logPairing m (ρ 0) (ρ 0) - (∫ z, liftSum N (fun _ => f) z ∂particleLaw m ρ s) -
      empiricalDivergence ρ (densityScore ρ w) e (kernelFields 0 U 0 0) s

variable {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ} {σN t : ℝ}

/-- The space-time Fisher identities used by the entropy argument follow
by integrating the full spatial gradient identity on the good slices. -/
theorem UncenteredEntropySolution.fisherGradient
    (h : UncenteredEntropySolution ρ w e F f W U σN t) (he : Orthonormal ℝ e) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), FisherGradient ρ w e s :=
  fisherGradient_of_joint h.measurable h.nonneg h.mass he h.fisher h.gradient

/-- Replacing the distributional divergence by its clipped representative
does not change the external term in (8). -/
theorem ExternalField.divergence_pairing {D s : ℝ} (h : ExternalField F f e D)
    (ρ : ℝ → (Fin N → Cell d) → ℝ) (hs : s ∈ Icc 0 t) :
    let m := Measure.pi (fun _ : Fin N => torusVolume d)
    (∫ z, liftSum N (fun _ => boundedDiv f D) z ∂particleLaw m ρ s) =
    (∫ z, liftSum N (fun _ => f) z ∂particleLaw m ρ s) := by
  intro m
  have he : ∀ᵐ z ∂(volume.restrict (Icc 0 t)).prod (volume : Measure (Cell d)),
      boundedDiv f D z.2 = f z.2 :=
    Measure.quasiMeasurePreserving_snd.ae h.boundedDiv_eq
  apply integral_congr_ae
  filter_upwards [particleLaw_ae_timePosition ρ hs he] with z hz
  exact Finset.sum_congr rfl fun i _ => hz i

end JabinWang
