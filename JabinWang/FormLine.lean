import JabinWang.InfinitesimalForm
import JabinWang.CoordinatePrimitive
import JabinWang.PairTestLaw

/-!
# A direct quadratic bound by the integral in dimensions zero and one
-/

namespace JabinWang

open MeasureTheory Set Filter Real Finset EnergyTest
open scoped ENNReal Topology ContDiff

noncomputable section

variable {d : ℕ} {φ k g : Cell d → ℝ} {a b A B C ε δ : ℝ}

theorem EnergyTest.line_square {φ : Cell 1 → ℝ} (hφ : PeriodicTest φ) :
    ∀ᵐ x ∂torusVolume 1, φ x ^ 2 ≤ 2 * cost φ := by
  have ht := square_test hφ
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico)] with x hx
  have h := ht.grid_line 0 (x := x) (hx 0 (Set.mem_univ _))
  have hc : Continuous (Function.update x (0 : Fin 1)) :=
    (contDiff_update (𝕜 := ℝ) 1 x 0).continuous
  have he := integral_preserving (torus_projection (0 : Fin 1))
    (ht.gridCost_continuous.comp hc).measurable
  have hz (y : Cell 1) : Function.update x 0 (y 0) = y := by
    funext j
    rw [Subsingleton.elim j 0,Function.update_self]
  simp only [Function.comp_apply,hz] at he
  rw [abs_of_nonneg (sq_nonneg _),← he] at h
  rw [cost,← integral_const_mul]
  refine h.trans (integral_mono ht.gridCost_integrable ((energy_integrable hφ).const_mul _) ?_)
  intro y
  simpa only [Nat.cast_one,one_add_one_eq_two] using square_grid hφ y

theorem EnergyTest.low_square (hd : d ≤ 1) (hφ : PeriodicTest φ) :
    ∀ᵐ x ∂torusVolume d, φ x ^ 2 ≤ 2 * cost φ := by
  rcases (show d = 0 ∨ d = 1 by omega) with rfl|rfl
  · refine ae_of_all _ fun x => ?_
    have he : (∫ y, φ y ^ 2 ∂torusVolume 0) = φ x ^ 2 := by
      rw [show (fun y => φ y ^ 2) = (fun _ => φ x ^ 2) from
        funext fun y => congrArg (fun z => φ z ^ 2) (Subsingleton.elim y x)]
      simp
    exact he.symm.le.trans ((square_le_cost hφ).trans
      (le_mul_of_one_le_left (cost_nonneg φ) one_le_two))
  exact line_square hφ

theorem FormBound.low_dimension (hd : d ≤ 1) (hi : Integrable g (torusVolume d))
    (he : (∫ x, |g x| ∂torusVolume d) ≤ ε / 2) : FormBound g ε := by
  have hε := (integral_nonneg (μ := torusVolume d) (fun x => abs_nonneg (g x))).trans he
  refine ⟨by linarith,hi,fun φ hφ => ?_⟩
  refine (integral_mono_ae ((square_test hφ).integrable_mul_right hi.abs)
    (hi.abs.mul_const (2 * cost φ)) ((low_square hd hφ).mono fun x hx =>
      mul_le_mul_of_nonneg_left hx (abs_nonneg _))).trans ?_
  rw [integral_mul_const,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ zero_lt_two).mp he) (cost_nonneg _)

end

end JabinWang
