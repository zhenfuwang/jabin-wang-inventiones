import JabinWang.DivergenceEnergy
import JabinWang.DivergenceRepresentative
import JabinWang.ClosedProduction

/-!
# The divergence estimate on every initial time interval
-/

namespace JabinWang
namespace DivergenceEstimate

open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace

noncomputable section

variable {N d : ℕ} {κ : KernelDistribution d}
  {U : Fin d → Cell d → ℝ} {B : ℝ}

open Finset InteractionFields

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ}
  {W : Fin d → Fin d → Cell d → ℝ}
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {σ T t : ℝ}

local notation "ν" => Measure.pi (fun _ : Fin N => torusVolume d)

theorem integrated (hN : 0 < N) (h : KernelSplit κ W U B) (he : Orthonormal ℝ e)
    (hB : 0 ≤ B) (ha : ParticleTestingData ρ w e F T) (ht : t ∈ Icc 0 T)
    {G : ℝ → ℝ} (hg : ContinuousOn G (Icc 0 T))
    (hc : ∀ s ∈ Icc 0 T, FiniteEntropyDensity ν (ρ s))
    (hm : ∀ s ∈ Icc 0 T, logPairing ν (ρ s) (ρ s) + 1 / 2 ≤ G s) :
    scoreEnergy (particleLaw ν ρ t) (empiricalPotential e (kernelFields 0 U 0 0)) ≤
      (d * (2 * B)^2) * ∫ s in (0:ℝ)..t, G s := by
  let b := empiricalPotential (N := N) e (kernelFields 0 U 0 0)
  have hs := Icc_subset_Icc_right (a := 0) ht.2
  haveI := particleLaw_finite ha.measurable ha.nonneg (fun s h => ha.mass s (hs h))
  have hb : ∀ i, MemLp (b i) 2 (particleLaw ν ρ t) := h.empirical_mem e
  have hi := scoreEnergy_eq_integral_spatialFisher ht.1 ha.measurable ha.nonneg hb
  have hu : (∫ s in (0:ℝ)..t, N * spatialFisher ν ρ b s) ≤
      ∫ s in (0:ℝ)..t, (d * (2 * B)^2) * G s := by
    refine intervalIntegral.integral_mono_on ht.1 (hi.2.const_mul _)
      (((hg.mono hs).intervalIntegrable_of_Icc ht.1).const_mul _) ?_
    intro s hst
    exact (spatial hN h he hB (hc s (hs hst))).trans
      (mul_le_mul_of_nonneg_left (hm s (hs hst)) (by positivity))
  rw [intervalIntegral.integral_const_mul, ← hi.1, mul_div_cancel₀ _
    (Nat.cast_pos.mpr hN : (0:ℝ) < N).ne', intervalIntegral.integral_const_mul] at hu
  exact hu

/-- The rate vanishes quadratically with the norm of the divergence.
The divergence-free part of the interaction can be arbitrarily large. -/
def growth (κ : KernelDistribution d) (σ : ℝ) : ℝ :=
  (d * (2 * (2 * negativeNorm (kernelDiv κ)))^2) / (2 * σ)

theorem growth_nonneg (κ : KernelDistribution d) (hσ : 0 < σ) :
    0 ≤ growth κ σ := by unfold growth; positivity

theorem budget (hN : 0 < N) (he : Orthonormal ℝ e) (hσ : 0 < σ)
    (hd : NegSobolev (kernelDiv κ)) (ha : ParticleTestingData ρ w e F T)
    (ht : t ∈ Icc 0 T) (hf : FisherData ρ w t)
    {G : ℝ → ℝ} (hg : ContinuousOn G (Icc 0 T))
    (hc : ∀ s ∈ Icc 0 T, FiniteEntropyDensity ν (ρ s))
    (hm : ∀ s ∈ Icc 0 T, logPairing ν (ρ s) (ρ s) + 1 / 2 ≤ G s) :
    let μ := particleLaw ν ρ t
    (-kernelParticleDivergence μ κ) ≤ σ / 2 * scoreEnergy μ (densityScore ρ w) +
      growth κ σ * ∫ s in (0:ℝ)..t, G s := by
  intro μ
  haveI : IsFiniteMeasure μ := particleLaw_finite ha.measurable ha.nonneg
    fun s h => ha.mass s (Icc_subset_Icc_right ht.2 h)
  obtain ⟨U, hU, hdiv⟩ := representative hd
  have hu := integrated hN hU he (mul_nonneg zero_le_two (negativeNorm_nonneg _)) ha ht hg hc hm
  obtain ⟨hs, hr⟩ := ha.coordinates he ht hf
  rw [action hdiv, hU.divergence_eq (fun i l hil => relative_ae_particleLaw ρ t i l hil)
    hs hr, neg_neg]
  refine (scoreCross_young hσ hs (hU.empirical_mem e)).trans (add_le_add le_rfl ?_)
  exact (div_le_div_of_nonneg_right hu (by positivity : (0:ℝ) ≤ 2 * σ)).trans_eq
    (div_mul_eq_mul_div _ _ _).symm

end

end DivergenceEstimate

end JabinWang
