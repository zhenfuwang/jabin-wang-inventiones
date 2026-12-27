import JabinWang.ReversibleFreeEnergy
import JabinWang.Proposition1

/-!
# The free-energy inequality for the solutions of Proposition 1
-/

namespace JabinWang

open MeasureTheory Set Finset InteractionFields
open scoped RealInnerProductSpace ENNReal ContDiff

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {F : Cell d → E} {κ : KernelDistribution d}
  {K : Fin d → Cell d → ℝ} {B T s σ : ℝ} {U : (Fin N → Cell d) → ℝ}
  {μ : Measure (ℝ × (Fin N → Cell d))}

/-- The same law and the same distributional gradient as in Proposition 1
satisfy free-energy dissipation at every time. -/
theorem Proposition1Solution.free_energy {p : (Fin N → Cell d) → ℝ} {θ : ℝ}
    (h : Proposition1Solution p ρ w e 0 0 κ θ σ T)
    (hg : ReversibleInteraction κ K U B) (he : Orthonormal ℝ e)
    (hσ : 0 < σ) (hs : s ∈ Icc 0 T) :
    let m := Measure.pi fun _ => torusVolume d
    let M := particleLaw m ρ s
    let J := fun (i : Fin N) z => σ • densityScore ρ w i z
    σ * logPairing m (ρ s) (ρ s) - (∫ x, ρ s x * U x ∂m) +
        scoreEnergy M (J - (configurationTest e U).grad) ≤
      σ * logPairing m p p - (∫ x, p x * U x ∂m) := by
  intro m M J
  have hx : (∫ x, p x * U x ∂m) = ∫ x, ρ 0 x * U x ∂m :=
    integral_congr_ae (h.initial_law.symm.mul (ae_eq_refl _))
  have hu : logPairing m p p = logPairing m (ρ 0) (ρ 0) := by
    apply integral_congr_ae
    filter_upwards [h.initial_law] with x heq using congrArg (fun r => r * Real.log r) heq.symm
  have h₀ := Set.left_mem_Icc.mpr (hs.1.trans hs.2)
  have hi := (absoluteKL_formula (ae_of_all _ (h.nonneg 0)) (h.mass 0 h₀)).1.mpr
    (h.nine 0 h₀).1.entropy
  rw [hx,hu]
  exact hg.free_energy he (h.testing hσ he hi h.nonneg h.mass) hs (h.nine s hs).1.fisher
    hσ.le (h.equation_at s hs) (h.nine s hs).1.dissipation

/-- For uniform initial data and centered U the mean potential bounds
both the entropy and the integrated relative score. -/
theorem Proposition1Solution.uniform_energy {θ : ℝ}
    (h : Proposition1Solution (fun _ => 1) ρ w e 0 0 κ θ σ T)
    (hg : ReversibleInteraction κ K U B) (he : Orthonormal ℝ e)
    (hσ : 0 < σ) (hs : s ∈ Icc 0 T)
    (hu : (∫ x, U x ∂Measure.pi fun _ => torusVolume d) = 0) :
    let m := Measure.pi fun _ => torusVolume d
    0 ≤ logPairing m (ρ s) (ρ s) ∧
    σ * logPairing m (ρ s) (ρ s) ≤ (∫ x, ρ s x * U x ∂m) := by
  intro m
  have hx := h.free_energy hg he hσ hs
  have hh := scoreEnergy_nonneg (particleLaw m ρ s)
    ((fun i z => σ • densityScore ρ w i z) - (configurationTest e U).grad)
  simp only [one_mul, hu, logPairing, Real.log_one, integral_zero, mul_zero, sub_zero] at hx
  have hc := (absoluteKL_formula (ae_of_all _ (h.nonneg s)) (h.mass s hs)).2
  refine ⟨ENNReal.toReal_nonneg.trans_eq hc, ?_⟩
  unfold logPairing m
  unfold m at hh
  linarith only [hh,hx]

end JabinWang
