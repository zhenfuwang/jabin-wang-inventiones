import Checks.LacunarySeries
import JabinWang.SingularTrace

/-!
# Mass, weak derivatives and moments of the infinite series
-/

namespace JabinWang
open MeasureTheory Real Set Filter Inviscid
open scoped ENNReal RealInnerProductSpace Topology ContDiff

namespace Checks.Lacunary

variable {T t σ τ B C : ℝ} {n m : ℕ} {φ : ℝ × Cell 2 → ℝ} {ψ : Cell 2 → ℝ}


theorem mode_continuous (σ : ℝ) (n : ℕ) :
    Continuous (fun z : ℝ × Cell 2 => mode σ z.1 n z.2) := by
  unfold mode amplitude wave
  fun_prop

/-- The same summation rule applies on the cell and on a space-time slab. -/
theorem pairing {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {z : α → ℝ × Cell 2} (hz : Measurable z) {u : α → ℝ} (hu : Integrable u μ)
    (hσ : 0 ≤ σ) :
    HasSum (fun n => ∫ a, mode σ (z a).1 n (z a).2 * u a ∂μ)
      ((∫ a, density σ (z a).1 (z a).2 * u a ∂μ) - ∫ a, u a ∂μ) := by
  have hd : Integrable (fun a => density σ (z a).1 (z a).2 * u a) μ :=
    hu.bdd_mul (((continuous hσ).measurable.comp hz).aestronglyMeasurable)
      ⟨3/2, fun a => (limits hσ (z a).1 (z a).2).2⟩
  rw [← integral_sub hd hu]
  refine hasSum_integral_of_dominated_convergence (fun n a => gain n * ‖u a‖)
    (fun n => (((mode_continuous σ n).measurable.comp hz).aestronglyMeasurable.mul
      hu.aestronglyMeasurable)) (fun n => ae_of_all _ fun a => ?_)
    (ae_of_all _ fun a => gains.summable.mul_right ‖u a‖) ?_ (ae_of_all _ fun a => ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (mode_bound hσ _ n _) (norm_nonneg _)
  · simpa only [← tsum_mul_right] using hu.norm.const_mul (∑' n, gain n)
  · simp only [density, add_mul, one_mul, add_sub_cancel_left]
    exact (series hσ _ _).hasSum.mul_right (u a)

theorem cell_pairing (hσ : 0 ≤ σ) (t : ℝ) (hψ : Integrable ψ (torusVolume 2)) :
    HasSum (fun n => ∫ x, mode σ t n x * ψ x ∂torusVolume 2)
      ((∫ x, density σ t x * ψ x ∂torusVolume 2) - ∫ x, ψ x ∂torusVolume 2) :=
  pairing (z := fun x => (t,x)) (measurable_const.prodMk measurable_id) hψ hσ

theorem mass (hσ : 0 ≤ σ) (t : ℝ) : (∫ x, density σ t x ∂torusVolume 2) = 1 := by
  have h := (cell_pairing hσ t (integrable_const 1)).tsum_eq
  simp [mode, integral_const_mul, mean] at h
  linarith

theorem moment (hσ : 0 ≤ σ) (t : ℝ) (n : ℕ) :
    (∫ x, density σ t x * wave n x ∂torusVolume 2) = amplitude σ t n / 2 := by
  have h := (cell_pairing hσ t (test n).integrable).tsum_eq
  rw [tsum_eq_single n, mean, sub_zero] at h
  · rw [← h]
    simp only [mode, mul_assoc, integral_const_mul, second]
    ring
  · intro m hm
    simp only [mode, mul_assoc, integral_const_mul, orthogonal hm, mul_zero]

theorem selected (hσ : 0 ≤ σ) (T : ℝ) :
    SelectedDensity (density σ) (Function.uncurry (density σ)) T (1/2) (3/2) π :=
  ⟨continuous hσ, periodic σ, fun z => (limits hσ z.1 z.2).1,
    fun z => (limits hσ z.1 z.2).2, mass hσ, lip hσ, ae_eq_refl _,
    ae_of_all _ fun _ => ae_eq_refl _⟩

theorem reference (hσ : 0 ≤ σ) (T : ℝ) :
    W1Reference (density σ) T (1/2) (3/2) π :=
  SingularFlow.selected_reference (selected hσ T) pi_pos.le

end Checks.Lacunary

end JabinWang
