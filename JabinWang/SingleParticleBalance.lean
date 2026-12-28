import JabinWang.SingleParticleAction
import JabinWang.SingleParticleCurrent

/-!
# From the one-particle equation to the scalar weak equation
-/

namespace JabinWang

open MeasureTheory Set Filter Inviscid
open scoped ENNReal Topology ContDiff RealInnerProductSpace

namespace SingleParticle

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {κ : KernelDistribution d} {F : Cell d → E} {f g : Cell d → ℝ}
  {ρ : ℝ → (Fin 1 → Cell d) → ℝ} {φ : ℝ × Cell d → ℝ}
  {σ T s : ℝ} {w : Fin 1 → ℝ × (Fin 1 → Cell d) → E}

theorem generator (h : Test φ) (he : Orthonormal ℝ e) (σ : ℝ)
    (hi : Integrable (density ρ s) (torusVolume d))
    (hc : ∀ j, Integrable (fun x => density ρ s x * ⟪F x,e j⟫) (torusVolume d)) :
    (∫ x, ρ s x * regularParticleTest e F σ (movingSum 1 φ) (s,x) ∂jointVolume 1 d) =
      (∫ x, density ρ s x * deriv (fun q => φ (q,x)) s ∂torusVolume d) +
      cellFluxAction (density ρ s) (torusVelocity 0 F (density ρ) e s) σ (fun y => φ (s,y)) := by
  obtain ⟨hd,heq⟩ := flux h (density ρ) hi hc σ
  have ht := ((RoughReference.Profile.time_test h).slice s).integrable_mul_right hi
  rw [integral, ← heq]
  simp only [regular h he, mul_add]
  simp only [h.time] at ht ⊢
  exact integral_add ht hd

/-- The particle interaction drops out before passing to the scalar
weak balance. All flux integrability assertions are on the original law. -/
theorem test_integral (hp : ProbabilityData ρ T) (hT : 0 ≤ T) (hc : ParticleCurrent ρ F T)
    (h : Test φ) (he : Orthonormal ℝ e)
    (hi : Integrable (regularParticleTest e F σ (movingSum 1 φ))
      (particleLaw (jointVolume 1 d) ρ T)) :
    let y := fun s => ∫ x, density ρ s x * deriv (fun q => φ (q,x)) s ∂torusVolume d
    let v := fun s => cellFluxAction (density ρ s) (torusVelocity 0 F (density ρ) e s)
      σ (fun x => φ (s,x))
    IntervalIntegrable y volume 0 T ∧ IntervalIntegrable v volume 0 T ∧
      (∫ z, regularParticleTest e F σ (movingSum 1 φ) z ∂particleLaw (jointVolume 1 d) ρ T) =
        (∫ s in (0 : ℝ)..T, y s) + (∫ s in (0 : ℝ)..T, v s) := by
  intro y v
  let w := fun s => ∫ x, ρ s x * regularParticleTest e F σ (movingSum 1 φ) (s,x) ∂jointVolume 1 d
  have hy := scalar_term hp hT h
  obtain ⟨hw,hw'⟩ := hp.spacetime_integral (right_mem_Icc.mpr hT) hi
  have ha : w =ᵐ[volume.restrict (uIoc 0 T)] (fun s => y s + v s) := by
    rw [uIoc_of_le hT,restrict_Ioc_eq_restrict_Icc]
    filter_upwards [integrable_slice hp, current hp hc e] with s hs hv
    exact generator h he σ hs hv
  have hv : IntervalIntegrable v volume 0 T := by
    refine (hw'.sub hy).congr_ae ?_
    filter_upwards [ha] with s hs
    exact (congrArg (· - y s) hs).trans (add_sub_cancel_left _ _)
  exact ⟨hy,hv,hw.trans ((intervalIntegral.integral_congr_ae_restrict ha).trans
    (intervalIntegral.integral_add hy hv))⟩

/-- Equation (6) for a singleton yields (2) with zero interaction
regardless of the kernel appearing in the particle equation. -/
theorem compact_flux (hp : ProbabilityData ρ T) (hT : 0 ≤ T)
    (hc : ParticleCurrent ρ F T) (he : Orthonormal ℝ e)
    (h : CompactParticleEquation ρ e F κ σ T) :
    CompactFluxEquation 0 F (density ρ) e σ T := by
  intro φ hs hu ht
  have hφ : Test φ := ⟨hs,hu⟩
  obtain ⟨hi,hq⟩ := h _ (hφ.moving 1) (compact ht)
  rw [interaction,add_zero,integral (fun x => ρ 0 x * movingSum 1 φ (0,x)),
    (test_integral hp hT hc hφ he hi).2.2] at hq
  simp only [movingSum,Fin.sum_univ_one,embed] at hq
  unfold FluxTestIdentity
  change _ + (∫ x, ρ 0 (fun _ => x) * φ (0,x) ∂torusVolume d) = _
  exact eq_neg_of_add_eq_zero_left ((add_right_comm _ _ _).trans hq)

end SingleParticle

end JabinWang
