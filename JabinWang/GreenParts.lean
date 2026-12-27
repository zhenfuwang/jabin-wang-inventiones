import JabinWang.GreenFlux

/-!
# Integration by parts after subtracting the value of the test at the origin
-/

namespace JabinWang
namespace SquareGreen

open Complex Filter Set
open Vortex MeasureTheory
open scoped Topology Real ContDiff

noncomputable section

variable {x : Cell 2} {z : ℂ} {s : ℝ}


variable {φ : Cell 2 → ℝ}

theorem displacement_point (j : Fin 2) (y : Cell 1) (s : ℝ) :
    displacement (point j y s) = point j (fun i => centered (y i)) (centered s) := by
  funext i
  by_cases hi : i = j
  · subst i; simp [displacement]
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
  simp [point, displacement]

theorem fluxDeriv_integrable (α : ℝ) (hφ : PeriodicTest φ) (h0 : φ 0 = 0) (j : Fin 2) :
    Integrable (fun x => Vortex.lift (fluxDeriv α j) x * φ x) (torusVolume 2) := by
  have hr := lift_integrable (lift_partial_continuous ((isCorrection α).regular (other j)) j)
  simp only [Vortex.lift, fluxDeriv, add_mul, mul_assoc]
  exact ((integrable_diag hφ h0 j).const_mul α).add
    ((hφ.integrable_mul_right hr).const_mul (rotation (other j)))

/-- Multiplication by a test vanishing at zero allows differentiation by
sections. Only the null set with zero transverse coordinate is omitted. -/
theorem flux_partial (α : ℝ) (hφ : PeriodicTest φ) (h0 : φ 0 = 0) (j : Fin 2) :
    TorusPartial (Vortex.lift (fun x => flux α j x * φ x))
      (Vortex.lift (fun x => fluxDeriv α j x * φ x + flux α j x * cellPartial j φ x)) j := by
  have eq (x : Cell 2) : φ (displacement x) = φ x := congrFun (lift_test hφ) x
  have eq' (x : Cell 2) : cellPartial j φ (displacement x) = cellPartial j φ x :=
    congrFun (lift_test (hφ.partial j)) x
  apply partial_of_sections (n := 1) j
  · unfold Vortex.lift
    simp only [eq]
    exact hφ.integrable_mul_right (flux_integrable α j)
  · unfold Vortex.lift
    simp only [eq, eq']
    exact (fluxDeriv_integrable α hφ h0 j).add
      ((hφ.partial j).integrable_mul_right (flux_integrable α j))
  have ha : ∀ᵐ s ∂volume.restrict (Ico (0 : ℝ) 1), centered s ≠ 0 :=
    ae_restrict_of_ae centered_ne_zero
  filter_upwards [(torus_projection (0 : Fin 1)).quasiMeasurePreserving.ae ha] with y hy
  let w : Cell 1 := fun i => centered (y i)
  have hw : w 0 ≠ 0 := hy
  let Y := point j w
  have hc := continuous_iff_continuousAt.mpr (fun s => (point_deriv j w s).continuousAt)
  have hf := continuous_iff_continuousAt.mpr (fun s => (hasDeriv_flux α j hw s).continuousAt)
  refine ⟨fun t => flux α j (Y t) * φ (Y t),
    fun t => fluxDeriv α j (Y t) * φ (Y t) + flux α j (Y t) * cellPartial j φ (Y t),
    fun t => (hasDeriv_flux α j hw t).mul (hasDeriv_point j w (hφ.1.of_le (by simp)) t),
    ((flux_continuous α j hw).mul (hφ.1.continuous.comp hc)).add
      (hf.mul ((hφ.partial j).1.continuous.comp hc)), ?_, ?_, ?_⟩
  · have htest : φ (Y (-(1/2))) = φ (Y (1/2)) := by
      simpa only [show -(1/2 : ℝ) + 1 = 1/2 by norm_num] using
        (test_on_circle (n := 1) hφ j w (-(1/2))).symm
    simp only [htest]
    exact congrArg (· * φ (Y (1/2))) (flux_faces α j
      (show w 0 ∈ Icc (-(1/2)) (1/2) from Ico_subset_Icc_self (centered_mem _)))
  · intro t
    exact congrArg (fun x => flux α j x * φ x) (displacement_point j y t)
  · intro t
    exact congrArg (fun x => fluxDeriv α j x * φ x + flux α j x * cellPartial j φ x)
      (displacement_point j y t)

theorem flux_parts (α : ℝ) (hφ : PeriodicTest φ) (h0 : φ 0 = 0) (j : Fin 2) :
    (∫ x, Vortex.lift (fluxDeriv α j) x * φ x ∂torusVolume 2) =
      -(∫ x, Vortex.lift (flux α j) x * cellPartial j φ x ∂torusVolume 2) := by
  have ht : PeriodicTest (fun _ : Cell 2 => (1 : ℝ)) :=
    ⟨contDiff_const, fun _ _ => rfl⟩
  have he := flux_partial α hφ h0 j _ ht
  have eq (x : Cell 2) : φ (displacement x) = φ x := congrFun (lift_test hφ) x
  have eq' (x : Cell 2) : cellPartial j φ (displacement x) = cellPartial j φ x :=
    congrFun (lift_test (hφ.partial j)) x
  apply eq_neg_of_add_eq_zero_left
  rw [← integral_add (fluxDeriv_integrable α hφ h0 j)
    ((hφ.partial j).integrable_mul_right (flux_integrable α j))]
  simpa [Vortex.lift, eq, eq', show cellPartial j (fun _ : Cell 2 => (1 : ℝ)) =
    fun _ => 0 by ext; simp [cellPartial]] using he

end

end SquareGreen

end JabinWang
