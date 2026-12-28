import JabinWang.ShearLogBarrier
import JabinWang.ShearDensity
import JabinWang.ShearComparison
import JabinWang.ShearBalance
import JabinWang.CellShift
import JabinWang.WeakEntropy

/-!
# An entropy bound uniform in the location and scale of the pole
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Waves Concentration
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

variable {δ s t : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {g : Cell m → ℝ}

variable {κ : KernelDistribution (m+1)} {η : ℝ → ℝ} {u : Cell m → ℝ}
  {ρ : ℝ → State N m → ℝ}

variable {p : State N m → ℝ} {w : Fin N → Slab N m → E}

variable {θ : ℝ} {c : Cell m}

def expScale (m : ℕ) := exp (log (1 + 2 * (m : ℝ)) / 2)

theorem expLog (hδ : 0 < δ) (y : Cell m) :
    exp (logBarrier δ y / 2) = expScale m * barrier δ (1/2) y := by
  rw [logBarrier, expScale, barrier, rpow_def_of_pos (shifted_pos hδ y), ← exp_add]
  congr 1
  ring

theorem log_exponential (hm : 1 < m) (hδ : 0 < δ) :
    (∫ y, exp (logBarrier δ y / 2) ∂torusVolume m) ≤ expScale m * mass m 1 := by
  have hm' : 0 < m := by omega
  have hi := power_integrable hm' (by exact_mod_cast hm : (1:ℝ) < m)
  simp_rw [expLog hδ]
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left (integral_mono_ae (barrier_test m hδ _).integrable hi ?_)
    (exp_pos _).le
  filter_upwards [radius_regular hm'] with y hy
  simpa only [mul_one_div, div_self (by norm_num : (2:ℝ) ≠ 0)] using
    barrier_le hδ.le (by norm_num : (0:ℝ) ≤ 1 / 2) hy.1 hy.2

def logCost (p : State N m → ℝ) :=
  2 * (logPairing (base N m) p p + log (expScale m * mass m 1))

theorem log_pairing (hm : 1 < m) (hp : FiniteEntropyDensity (base N m) p)
    (hδ : 0 < δ) (i : Fin N) (c : Cell m) :
    (∫ x, p x * logBarrier δ (observe i x + c) ∂base N m) ≤ logCost p := by
  let A := fun y : Cell m => exp (logBarrier δ y / 2)
  have hu := logBarrier_test m hδ
  have ha : PeriodicTest A :=
    ⟨(hu.1.div_const 2).exp, fun z y => congrArg (fun t => exp (t / 2)) (hu.2 z y)⟩
  have hv := ha.shift c
  have hi := (observe_preserving m i).integrable_comp_of_integrable hv.integrable
  have he : (∫ x, A (observe i x + c) ∂base N m) ≤ expScale m * mass m 1 := by
    rw [integral_preserving (observe_preserving m i) hv.1.continuous.measurable,
      integral_cell_shift ha.2]
    exact log_exponential hm hδ
  have hj := (pairing_integrable hp.integrable i (hu.shift c)).div_const 2
  have hb := hp.expectation_le (Φ := fun x => logBarrier δ (observe i x + c) / 2)
    1 (by simpa only [mul_div_assoc] using hj) hi he
  simp only [normalizedEntropy, Nat.cast_one, div_one, ← mul_div_assoc, integral_div] at hb
  unfold logCost logPairing
  linarith only [hb]

end

end Shear

end JabinWang
