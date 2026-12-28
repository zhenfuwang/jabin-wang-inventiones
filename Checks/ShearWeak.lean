import JabinWang.ShearWeakEndpoint
import JabinWang.Theorem1Form
import Checks.ShearMultiplier

/-!
# Checks of the weak critical speed and the closed particle equation
-/

namespace JabinWang

namespace Checks.ShearBoundary

open MeasureTheory Filter Set Shear Waves
open scoped ENNReal Topology

noncomputable section


variable {N : ℕ} {T σ : ℝ}

theorem strict_endpoint :
    let g := power (m := 3) 2
    WeakTail (torusVolume 3) (3/2) g 4 ∧
    ¬ MemLp g (ENNReal.ofReal (3/2)) (torusVolume 3) ∧
    ¬ TorusMultiplier g ∧ FormMultiplier g := by
  have hm : 0 < 3 := by decide
  have hh := power_endpoint hm (by norm_num : (0:ℝ) < 2)
  norm_num [Real.rpow_two] at hh
  exact ⟨hh.1,hh.2,by rw [power_multiplier_iff hm]; norm_num,
    (power_form_iff hm).mpr (by norm_num)⟩

theorem weak_initial (hn : 0 < N) (ht : 0 < T) (hs : 0 < σ)
    {p : State N 3 → ℝ} (hp : FiniteEntropyDensity (base N 3) p) :
    let g := power (m := 3) 2
    ∃ ρ w, Solution p ρ w basis g interaction σ σ T ∧
      Theorem1 ρ (fun _ _ => 1) basis (field basis g) 0 interaction T σ σ 1 ∧
      ParticleEquationAt ρ ρ basis (field basis g) interaction σ T := by
  have hm : 0 < 3 := by decide
  obtain ⟨hk,hd,ha⟩ := admissible_kernel
  have hf := divergence basis.orthonormal (power_measurable 3 2) (power_periodic 2)
    (power_integrable hm (by norm_num))
  obtain ⟨ρ,w,h⟩ := weak_solution (by norm_num : (↑(3:ℕ):ℝ) / 2 ≤ 3/2)
    hn ht hs le_rfl basis hk hd ha hf hp strict_endpoint.1
  exact ⟨ρ,w,h,h.uniform,h.equation_at T (right_mem_Icc.mpr ht.le)⟩

theorem planar_form :
    FormMultiplier (power (m := 2) (3/2)) ∧ ¬ FormMultiplier (power (m := 2) 2) := by
  rw [power_form_iff (by decide : 0 < 2),power_form_iff (by decide : 0 < 2)]
  norm_num

theorem critical_exponent (hn : 0 < N) (ht : 0 < T) (hs : 0 < σ) {q : ℝ} (hq : 1 ≤ q) :
    (∀ g : Cell 3 → ℝ, BoundedDivergence (field basis g) 0 basis →
      (∃ B, WeakTail (torusVolume 3) q g B) →
      ∀ p : State N 3 → ℝ, FiniteEntropyDensity (base N 3) p →
        ∃ ρ w, Solution p ρ w basis g interaction σ σ T) ↔ (3:ℝ)/2 ≤ q := by
  obtain ⟨hk,hd,ha⟩ := admissible_kernel
  simpa using (weak_iff hn ht hs le_rfl basis hk hd ha hq one_pos).1

end

end Checks.ShearBoundary

end JabinWang
