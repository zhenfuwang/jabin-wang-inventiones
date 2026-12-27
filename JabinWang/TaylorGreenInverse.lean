import JabinWang.LabelObservation
import JabinWang.TaylorGreenMoment
import JabinWang.TaylorGreenLimit

/-!
# Detecting a viscosity mismatch by one Fourier observable
-/

namespace JabinWang
namespace TaylorGreen

open MeasureTheory Set Filter Fluid SquareGreen
open Waves (k k_pos)
open scoped ContDiff Topology

noncomputable section

variable {σ T t : ℝ}


open Inviscid

variable {N : ℕ} {τ a : ℝ} {ρ : ℝ → (Fin N → Cell 2) → ℝ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {e : Fin 2 → E}

def signal (σ t : ℝ) := amplitude σ (t,center) / 8

theorem signal_pos (σ t : ℝ) : 0 < signal σ t :=
  div_pos (amplitude_pos _ _) (by norm_num)

/-- The viewing time may be the terminal time. The empirical law
compared with each reference is the same, possibly correlated law. -/
theorem signal_bound {a b : ℝ} (hN : 0 < N) (hσ : 0 ≤ σ)
    (hρ : ProductLaw ρ e (density σ 0) circulation τ T) (ht : t ∈ Icc 0 T)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hτ' : particleKL (torusVolume 2) (ρ t) (density τ t) ≤ ENNReal.ofReal a)
    (hσ' : particleKL (torusVolume 2) (ρ t) (density σ t) ≤ ENNReal.ofReal b) :
    (signal τ t - signal σ t) ^ 2 ≤ 4 * (a + b) := by
  have hm : Measurable (ρ t) :=
    hρ.limit.measurable.comp (measurable_const.prodMk measurable_id)
  have hpos {s : ℝ} (hs : 0 ≤ s) (x : Cell 2) : 0 < density s t x :=
    (by norm_num : (0 : ℝ) < 1/2).trans_le (bounds hs ht.1 x).1
  have h := (hρ.symmetric ht).reference_gap hN (ae_of_all _ (hρ.limit.nonneg t))
    (hρ.limit.mass t ht) hm (hpos hρ.positive.le)
    ((density_smooth τ).slice t).1.continuous.measurable (mass _ _) (hpos hσ)
    ((density_smooth σ).slice t).1.continuous.measurable (mass _ _)
    mode_test.1.continuous.measurable mode_bound ha hb hτ' hσ'
  rw [expectation,expectation] at h
  exact h

/-- A uniform upper bound on both entropies controls the mismatch
in the observable. The constant for the matching comparison is fixed
before the viscosity is chosen. -/
theorem signal_estimate (e : OrthonormalBasis (Fin 2) ℝ E) (hT : 0 < T) (hσ : 0 ≤ σ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ N : ℕ, 0 < N → ∀ τ : ℝ, ∀ ρ : ℝ → (Fin N → Cell 2) → ℝ,
      ProductLaw ρ e (density σ 0) circulation τ T → ∀ b : ℝ, 0 ≤ b →
      particleKL (torusVolume 2) (ρ T) (density σ T) ≤ ENNReal.ofReal b →
      (signal τ T - signal σ T) ^ 2 ≤ 4 * (A / N + b) := by
  obtain ⟨L,hL,h⟩ := matching_laws e
  have ha := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hL hT.le))
  refine ⟨_, ha, fun N hN τ ρ hρ b hb hk => ?_⟩
  have hρ' := hρ
  rw [initial_eq σ τ] at hρ'
  have hm := (h T hT τ hρ.positive N hN).2 ρ hρ'
  have ht := right_mem_Icc.mpr hT.le
  exact signal_bound hN hσ hρ ht (div_nonneg ha (Nat.cast_nonneg _)) hb
    ((particleKL_le_intervalKL ht).trans hm) hk

theorem signal_ratio (σ τ T : ℝ) :
    signal σ T * Real.exp (2 * k ^ 2 * T * (σ - τ)) = signal τ T := by
  unfold signal amplitude
  rw [div_mul_eq_mul_div, ← Real.exp_add]
  dsimp only
  ring_nf

theorem signal_inverse (hT : 0 < T) (hl : signal σ T / 2 ≤ signal τ T) :
    signal σ T * k ^ 2 * T * |σ - τ| ≤ |signal τ T - signal σ T| := by
  have hσ := signal_pos σ T
  have hτ := signal_pos τ T
  rcases le_total τ σ with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have hb := mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (2 * k ^ 2 * T * (σ - τ))) hσ.le
    rw [signal_ratio] at hb
    refine le_trans ?_ (le_abs_self _)
    have hn := mul_nonneg (mul_nonneg (mul_nonneg hσ.le (sq_nonneg k)) hT.le)
      (sub_nonneg.mpr h)
    linarith
  rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub, abs_sub_comm]
  have hb := mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (2 * k ^ 2 * T * (τ - σ))) hτ.le
  rw [signal_ratio] at hb
  refine le_trans ?_ (le_abs_self _)
  have hn := mul_le_mul_of_nonneg_right hl
    (mul_nonneg (mul_nonneg (sq_nonneg k) hT.le) (sub_nonneg.mpr h))
  linarith

end

end TaylorGreen

end JabinWang
