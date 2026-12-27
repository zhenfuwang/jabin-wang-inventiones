import Checks.LabelEvolution
import Checks.LabelCounterexample
import JabinWang.IncompressibleChaos

/-!
# Uniform entropy convergence with a persistent exceptional pair
-/

namespace JabinWang
namespace Checks.Labels
open MeasureTheory Set Real
open scoped ENNReal RealInnerProductSpace

variable {N : ℕ}

variable {p : (Fin N → Cell 2) → ℝ} {a : Fin 2 ↪ Fin N}

theorem pair_lower (hm : ∫ x, p x ∂Measure.pi (fun _ => torusVolume 2) = 1)
    (hi : 2 / 5 ≤ ∫ x, p x * mode a x ∂Measure.pi fun _ => torusVolume 2) :
    ENNReal.ofReal (2 / 5) ≤ eLpNorm (marginalDensity (torusVolume 2) a p - fun _ => 1)
      1 (Measure.pi fun _ => torusVolume 2) := by
  let m := Measure.pi (fun _ : Fin 2 => torusVolume 2)
  let b : Fin 2 ↪ Fin 2 := Function.Embedding.refl _
  have hb : BoundedObservable (mode b) := ⟨(mode_test b).1.continuous.measurable,1,mode_abs b⟩
  have hl := l1_test_le (integrable_of_integral_eq_one (marginalDensity_mass a hm))
    (integrable_const (μ := m) 1) hb.measurable (mode_abs b)
  rw [marginalDensity_test a hm hb] at hl
  simp only [one_mul,mode_mean b,sub_zero] at hl
  exact (ENNReal.ofReal_le_ofReal hi).trans hl

/-- The total entropy per particle tends to zero. The same two labels
stay a fixed distance away from independence over the entire interval. -/
theorem persistence (a : Fin 2 ↪ Fin N) :
    ∃ ρ w, Proposition1Solution (initial a) ρ w shearBasis 0 0 kernel diffusivity diffusivity 1 ∧
      intervalKL ρ (fun _ _ => 1) 1 ≤ ENNReal.ofReal (1 / N) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ENNReal.ofReal (2 / 5) ≤
        eLpNorm (marginalDensity (torusVolume 2) a (ρ s) - fun _ => 1)
          1 (Measure.pi fun _ => torusVolume 2) := by
  have hn : 0 < N := (Nat.zero_le _).trans_lt (a 0).isLt
  have hf := zero_field shearBasis
  obtain ⟨ρ,w,h⟩ := proposition1 hn one_pos positive le_rfl (EuclideanSpace.basisFun (Fin 2) ℝ)
    membership divergence.div_mem hf MemLp.zero (ae_of_all _ fun x => (initial_pos a x).le)
    (initial_mass a) (initial_entropy a).1
  refine ⟨ρ,w,h,?_,fun s hs =>
    pair_lower (h.mass s hs) (moment_ge hs (h.equation_at s hs) h.initial_law)⟩
  have hE := initial_entropy a
  have he := (absoluteKL_formula (ae_of_all _ fun x => (initial_pos a x).le) (initial_mass a)).2
  rw [(h.incompressible zero_le_one positive shearBasis_orthonormal membership divergence hf).1,
    ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hn),ENNReal.ofReal_natCast]
  refine ENNReal.div_le_div_right ?_ _
  exact (ENNReal.ofReal_toReal hE.1).symm.trans_le (ENNReal.ofReal_le_ofReal (he.trans_le hE.2))

end Checks.Labels

end JabinWang
