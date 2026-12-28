import JabinWang.RandomLabelTranslation
import JabinWang.ReversibleEvolution
import JabinWang.IncompressibleChaos

/-!
# Free energy with a randomly placed initial bias
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ENNReal ContDiff

variable {N d : ℕ} {φ ψ : Config N d → ℝ} {u : Cell d → ℝ}

open InteractionFields

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → Config N d → ℝ} {w : Fin N → SpaceTime N d → E} {e : Fin d → E}
  {κ : KernelDistribution d} {K : Fin d → Cell d → ℝ} {U : Config N d → ℝ}
  {B A T θ s σ : ℝ}

variable (h : Proposition1Solution (randomLabel N u) ρ w e 0 0 κ θ σ T)
  (hN : 0 < N) (hσ : 0 < σ) (he : Orthonormal ℝ e)
  (hg : ReversibleInteraction κ K U B) (ht : ∀ z : Cell d, Function.Periodic U (fun _ => z))
  (hc : (∫ x, U x ∂base N d) = 0) (hb : ∀ x, U x ≤ A)
  (hu : Measurable u) (hn : ∀ x, 0 ≤ u x) (hf : FiniteEntropyDensity (torusVolume d) u)
include h hN hσ he hg ht hc hb hu hn hf

/-- Only the entropy of one site enters the estimate. The potential
is centered and bounded from above, with no lower bound in the cost. -/
theorem Proposition1Solution.randomLabel_energy (hs : s ∈ Icc 0 T) :
    let M := particleLaw (base N d) ρ s
    let J := fun (i : Fin N) z => σ • densityScore ρ w i z
    σ * logPairing (base N d) (ρ s) (ρ s) +
      scoreEnergy M (J - (configurationTest e U).grad) ≤
        σ * (absoluteKL (torusVolume d) u).toReal + A := by
  intro M J
  obtain ⟨hi,hl⟩ := randomLabel_entropy hN hu hn hf
  have hfin := (absoluteKL_formula hf.nonneg hf.mass).1.mpr hf.finite
  have hr : logPairing (base N d) (randomLabel N u) (randomLabel N u) ≤
      (absoluteKL (torusVolume d) u).toReal :=
    (absoluteKL_formula hi.nonneg hi.mass).2.symm.trans_le (ENNReal.toReal_mono hfin hl)
  have h₀ := randomLabel_invariant hN hu hf.mass hg.test ht
  rw [hc] at h₀
  have ha : (∫ x, ρ s x * U x ∂base N d) ≤ A := by
    have hi' := integrable_of_integral_eq_one (h.mass s hs)
    refine (integral_mono (hg.test.weighted hi') (hi'.mul_const A)
      (fun x => mul_le_mul_of_nonneg_left (hb x) (h.nonneg s x))).trans_eq ?_
    rw [integral_mul_const,h.mass s hs,one_mul]
  have hx := h.free_energy hg he hσ hs
  simp only [base] at h₀ ha hr
  dsimp only at hx
  rw [h₀,sub_zero] at hx
  unfold J M base
  linarith only [hx,ha,mul_le_mul_of_nonneg_left hr hσ.le]

/-- The normalized entropy bound is uniform in both time and particle
count when the potential ceiling and the one-site law are fixed. -/
theorem Proposition1Solution.randomLabel_kl (hs : s ∈ Icc 0 T) :
    particleKL (torusVolume d) (ρ s) (fun _ => 1) ≤
      ENNReal.ofReal (((absoluteKL (torusVolume d) u).toReal + A / σ) / N) := by
  have hh := h.randomLabel_energy hN hσ he hg ht hc hb hu hn hf hs
  have ha := scoreEnergy_nonneg (particleLaw (base N d) ρ s)
    ((fun (i : Fin N) z => σ • densityScore ρ w i z) - (configurationTest e U).grad)
  have hv : logPairing (base N d) (ρ s) (ρ s) ≤ (absoluteKL (torusVolume d) u).toReal + A / σ := by
    rw [← sub_le_iff_le_add',le_div_iff₀' hσ]
    linarith only [hh,ha]
  obtain ⟨hi,hq⟩ := absoluteKL_formula (ae_of_all _ (h.nonneg s)) (h.mass s hs)
  rw [particleKL_uniform,ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hN),ENNReal.ofReal_natCast]
  refine ENNReal.div_le_div_right ?_ _
  rw [← ENNReal.ofReal_toReal (hi.mpr (h.nine s hs).1.entropy),hq]
  exact ENNReal.ofReal_le_ofReal hv

end JabinWang
