import JabinWang.RepulsiveDrift
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Quadratic entropy growth from the uniform initial law
-/

namespace JabinWang

open MeasureTheory Set InteractionFields
open scoped RealInnerProductSpace ENNReal ContDiff

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {F : Cell d → E} {κ : KernelDistribution d}
  {K : Fin d → Cell d → ℝ} {B T s σ : ℝ} {U : (Fin N → Cell d) → ℝ}
  {μ : Measure (ℝ × (Fin N → Cell d))}

variable {r a L V : ℝ} {p : (Fin N → Cell d) → ℝ}

namespace RepulsivePotential

open Real

variable (h : RepulsivePotential κ K U B r a L V)
  (he : Orthonormal ℝ e) (hσ : 0 < σ)
  (hp : Proposition1Solution (fun _ => 1) ρ w e 0 0 κ σ σ T)

include h he hσ hp

theorem lower (hs : s ∈ Icc 0 T) :
    gain σ r a L V s ^ 2 / (4 * V) ≤ logPairing (base N d) (ρ s) (ρ s) := by
  have hg : 0 ≤ gain σ r a L V s := by
    rcases hs.1.eq_or_lt with ht|ht
    · simp [← ht,gain]
    · exact (h.gain_pos hσ ht).le
  have hV := h.moment
  rw [div_le_iff₀ (by positivity), mul_comm (logPairing _ _ _)]
  exact (pow_le_pow_left₀ hg (h.mean_lower he hσ hp hs) 2).trans
    (h.square_le (finite hp hs) (h.mean_nonneg he hσ hp hs))

theorem uniform_upper (hs : s ∈ Icc 0 T) :
    logPairing (base N d) (ρ s) (ρ s) ≤ 1 / σ := by
  rw [le_div_iff₀' hσ]
  refine (hp.uniform_energy h.toReversibleInteraction he hσ hs h.centered).2.trans ?_
  refine le_trans ?_ (hp.mass s hs).le
  refine integral_mono_ae ((JointPeriodicTest.observable h.test).weighted
    (integrable_of_integral_eq_one (hp.mass s hs))) (integrable_of_integral_eq_one (hp.mass s hs)) ?_
  exact ae_of_all _ fun x => mul_le_of_le_one_right (hp.nonneg _ _) (h.ceiling x)

/-- The free-energy bound retains no factor of time. Returning to (8)
and integrating the mean potential gives the quadratic onset. -/
theorem quadratic_upper (hs : s ∈ Icc 0 T) :
    logPairing (base N d) (ρ s) (ρ s) ≤ r * L * s^2 / 2 := by
  let M := particleLaw (base N d) ρ s
  haveI : IsFiniteMeasure M := particleLaw_finite hp.measurable hp.nonneg
    (fun q hq => hp.mass q (Icc_subset_Icc_right hs.2 hq))
  have h₀ := left_mem_Icc.mpr (hs.1.trans hs.2)
  have hf := (absoluteKL_formula (ae_of_all _ (hp.nonneg 0)) (hp.mass 0 h₀)).1.mpr
    (hp.nine 0 h₀).1.entropy
  have hz : logPairing (base N d) (ρ 0) (ρ 0) = 0 := by
    unfold logPairing
    refine Eq.trans (integral_congr_ae (g := fun _ => (0:ℝ)) ?_) (by simp)
    filter_upwards [hp.initial_law] with x hx
    simp [hx]
  have ht := hp.testing hσ he hf hp.nonneg hp.mass
  have hd := (h.production he ht hs (hp.nine s hs).1.fisher).1
  have hi : Integrable (fun z => jointLaplacian U z.2) M :=
    continuous_particle_integrable ((continuous_jointLaplacian h.test.1).comp continuous_snd)
  obtain ⟨hb,hu⟩ := particleLaw_integral hs.1 hp.measurable hp.nonneg hi
  have hl : Continuous (fun t : ℝ => -(r*L)*t) := by fun_prop
  have ha := intervalIntegral.integral_mono_on hs.1 (hl.intervalIntegrable 0 s) hu
    (fun t ht => show -(r*L)*t ≤ ∫ x, ρ t x * jointLaplacian U x ∂base N d from by
      simp_rw [h.laplacian, mul_left_comm (ρ t _) (-r)]
      rw [integral_const_mul, ← neg_mul r L, mul_assoc]
      exact mul_le_mul_of_nonpos_left (h.mean_upper he hσ hp (Icc_subset_Icc_right hs.2 ht))
        (neg_nonpos.mpr h.rate.le))
  rw [intervalIntegral.integral_const_mul, integral_id,
    zero_pow (by decide : 2 ≠ 0), sub_zero, ← hb, ← hd] at ha
  have hk := (kernelDissipation_iff_ceiling hp.measurable hp.nonneg).mp
    (hp.nine s hs).1.dissipation
  simp only [entropyCeiling, liftSum, Pi.zero_apply, Finset.sum_const_zero, integral_zero,
    sub_zero] at hk
  unfold M at *
  unfold base at *
  linarith only [hk, ha, hz, mul_nonneg hσ.le (scoreEnergy_nonneg M (densityScore ρ w))]

end RepulsivePotential

end JabinWang
