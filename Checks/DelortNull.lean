import Checks.InviscidVortex
import JabinWang.Theorem2Essential

/-!
# A vortex with exceptional values at the lattice points

The velocity is not odd at zero and the divergence there is one.
The essential velocity and divergence bounds remain one and zero.
Both the full transposed equation and (15) use these representatives.
-/

namespace JabinWang.Checks.VortexHeat
open MeasureTheory Set Vortex Inviscid

noncomputable def spike (x : Cell 2) : ℝ := if ‖torusPoint x‖ = 0 then 1 else 0

noncomputable def exceptional (j : Fin 2) (x : Cell 2) := cutoffKernel 1 j x + spike x

theorem spike_zero : spike 0 = 1 := by
  have hz : torusPoint (0 : Cell 2) = 0 := by funext j; simp [torusPoint]
  simp [spike, hz]

theorem exceptional_zero (j) : exceptional j 0 = 1 := by
  rw [exceptional, spike_zero, (cutoff_velocity 1).zero, zero_add]

theorem spike_periodic (b : Fin 2 → ℤ) : Function.Periodic spike (fun i => (b i : ℝ)) := by
  intro x
  have he := distance_periodic b x
  dsimp only at he
  simp [spike, he]

theorem spike_measurable : Measurable spike :=
  Measurable.ite (measurableSet_eq_fun continuous_torusPoint.norm.measurable measurable_const)
    measurable_const measurable_const

theorem spike_ae : (0 : Cell 2 → ℝ) =ᵐ[volume] spike := by
  apply periodic_ae_eq (fun _ _ => rfl) spike_periodic
  filter_upwards [distance_positive (by decide : 0 < 2)] with x hx
  simp [spike, hx.ne']

theorem exceptional_ae (j) : cutoffKernel 1 j =ᵐ[volume] exceptional j := by
  filter_upwards [spike_ae] with x hx
  simp [exceptional, ← hx]

theorem exceptional_odd : EssentialOdd exceptional 1 := by
  have hv : OddVelocity (cutoffKernel 1) 1 := by simpa using cutoff_velocity 1
  refine ⟨by decide, fun j => ⟨?_, ?_⟩⟩
  · filter_upwards [ae_restrict_of_ae (exceptional_ae j)] with x hx
    rw [← hx]
    exact hv.size j x
  · filter_upwards [distance_positive (by decide : 0 < 2)] with x hx
    simp [exceptional, spike, hv.odd, distance_neg, hx.ne']

theorem exceptional_kernel : EssentialKernel exceptional spike 1 0 := by
  have hk : IntegrableKernel (cutoffKernel 1) 0 := (cutoff_correction 1).biot_integrable 1
  refine ⟨fun i => (hk.measurable i).add spike_measurable,
    fun i b => (hk.periodic i b).add (spike_periodic b), zero_le_one, Or.inr exceptional_odd,
    spike_measurable, spike_periodic, ?_, fun φ hφ => ?_⟩
  · filter_upwards [ae_restrict_of_ae spike_ae] with x hx
    simp [← hx]
  · rw [← functionKernel_congr exceptional_ae, hk.divergence.action _ hφ]
    have he : (0 : Cell 2 → ℝ) =ᵐ[torusVolume 2] spike := ae_restrict_of_ae spike_ae
    exact integral_congr_ae (he.mul (ae_eq_refl _))

theorem exceptional_particle (N : ℕ) {t : ℝ} (ht : 0 < t) :
    WeakSolution (N := N) (fun _ _ => 1) 0 shearBasis 0 0 exceptional spike 1 0 t := by
  have hv : OddVelocity (cutoffKernel 1) 1 := by simpa using cutoff_velocity 1
  have hx : ExchangeableOn (N := N) (d := 2) (fun _ _ => 1) t :=
    ae_of_all _ fun _ _ => ae_eq_refl _
  have hh := DelortSolution.of_function (uniform_zero N ht) hx shearBasis_orthonormal hv
  exact WeakSolution.of_delort ⟨hh.toEnergyPath.congr_div spike_ae,
    hh.equation.congr_kernel exceptional_ae, hh.gradient⟩ exceptional_odd

theorem exceptional_comparison {t : ℝ} (ht : 0 < t) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ N : ℕ, 0 < N →
      LinearEstimate (N := N) (fun _ _ => 1) (heatProfile 0) M 1 0 0 t := by
  have he := inviscid t
  unfold K at he
  rw [functionKernel_congr exceptional_ae] at he
  obtain ⟨M, hM, hu⟩ := theorem2_essential (by decide : 0 < 2) ht le_rfl
    (by norm_num : (0 : ℝ) < 1 / 2) shearBasis_orthonormal (zero_field _) exceptional_kernel
    (VanishingHeat.reference t) he
  exact ⟨M, hM, fun N hN => by simpa using hu N hN 0 le_rfl _ _ (exceptional_particle N ht)⟩

end JabinWang.Checks.VortexHeat
