import JabinWang.ShearObstruction
import JabinWang.ShearGain

/-!
# Integrability of the singular moments including the endpoint
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Waves Concentration
open Set hiding center
open scoped Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

variable {δ s t : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {g : Cell m → ℝ}

variable {κ : KernelDistribution (m+1)} {η : ℝ → ℝ} {u : Cell m → ℝ}
  {ρ : ℝ → State N m → ℝ}

variable {p : State N m → ℝ} {w : Fin N → Slab N m → E}
theorem cutoff_limit (hm : 0 < m) (hp : Integrable p (base N m)) (i : Fin N) :
    Tendsto (fun r : ℝ => ∫ x, p x * cutoff m r (observe i x) ∂base N m)
      (𝓝[>] 0) (𝓝 0) := by
  suffices h : Tendsto (fun r : ℝ => ∫ x, p x * cutoff m r (observe i x) ∂base N m)
      (𝓝[>] 0) (𝓝 (∫ _ : State N m, (0 : ℝ) ∂base N m)) by simpa only [integral_zero] using h
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖p x‖) ?_ ?_ hp.norm ?_
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
    exact (pairing_integrable hp i (cutoff_periodic _ hr.1)).aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
    exact ae_of_all _ fun x => by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (cutoff_bound hr.1 hr.2 _)
  filter_upwards [(observe_preserving m i).quasiMeasurePreserving.ae (radius_pos hm)] with x hx
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,Ioc_mem_nhdsGT hx] with r hr hr'
  rw [cutoff_zero hr.1 hr.2 (by linarith [hr.1,hr'.2] : r/4 ≤ radius (observe i x)),mul_zero]

theorem threshold (hm : 0 < m) (ha : (m:ℝ) ≤ a) (i : Fin N)
    {c : ℝ} (hc : 0 < c) (hl : ∀ᵐ x ∂base N m, c * power a (observe i x) ≤ p x) :
    ¬ Integrable p (base N m) := by
  intro hi
  have h₀ : (0:ℝ) < m := Nat.cast_pos.mpr hm
  apply (mul_pos hc (weight_pos m)).not_ge
  refine ge_of_tendsto (cutoff_limit hm hi i) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
  simpa only [sub_self,rpow_zero,one_mul] using initial_lower hm (h₀.le.trans ha)
    (a := 2) (by linarith) i hc hi hl hr.1 hr.2

theorem power_integrable_iff (hm : 0 < m) :
    Integrable (power a) (torusVolume m) ↔ a < m := by
  refine ⟨fun hi => lt_of_not_ge fun ha => ?_,power_integrable hm⟩
  have hp := (observe_preserving m (0 : Fin 1)).integrable_comp_of_integrable hi
  exact threshold hm ha (0 : Fin 1) one_pos (ae_of_all _ fun _ => by simp) hp

end

end Shear

end JabinWang
