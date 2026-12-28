import JabinWang.DivergenceIntegrated
import JabinWang.Proposition1Energy
import JabinWang.IntegralGronwall

/-!
# An entropy and Fisher bound insensitive to the solenoidal part of the kernel
-/

namespace JabinWang
namespace DivergenceEstimate

open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace

noncomputable section

variable {N d : ℕ} {κ : KernelDistribution d}
  {U : Fin d → Cell d → ℝ} {B : ℝ}

open Finset InteractionFields

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ}
  {W : Fin d → Fin d → Cell d → ℝ}
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {σ T t : ℝ}

local notation "ν" => Measure.pi (fun _ : Fin N => torusVolume d)

/-- Reserve half of the diffusion in (8). Keeping its contribution in
the upper bound produces a continuous majorant for the entropy. -/
theorem reserve (h : ClosedEntropySolution ρ w e F f κ σ T)
    (h₀ : absoluteKL ν (ρ 0) ≠ ∞) (ht : t ∈ Icc 0 T) :
    logPairing ν (ρ t) (ρ t) + σ / 2 * (totalFisher ρ w t).toReal ≤
      entropyCeiling ρ w f κ (σ / 2) t := by
  have hf := h.finiteAt h₀ t ht
  have hh := (kernelDissipation_iff_ceiling h.measurable h.nonneg).mp hf.dissipation
  have he : (totalFisher ρ w t).toReal = scoreEnergy (particleLaw ν ρ t) (densityScore ρ w) :=
    (hf.fisher.totalFisher_toReal h.measurable (ae_of_all _ fun _ => h.nonneg _ _)).trans
      (scoreEnergy_densityScore h.measurable h.nonneg).symm
  rw [he]
  dsimp only [entropyCeiling] at hh ⊢
  linarith only [hh]

private theorem arrange {a b c k I P Q : ℝ} (h₁ : -c ≤ k * I + Q)
    (h₂ : -b ≤ P) :
    a - b - c - k * I + 1 / 2 ≤ a + 1 / 2 + P + Q := by linarith

/-- The same continuous upper bound on the external production may
be used throughout the time interval. -/
theorem estimate (hN : 0 < N) (hT : 0 ≤ T) (hσ : 0 < σ) (he : Orthonormal ℝ e)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h : ClosedEntropySolution ρ w e F f κ σ T) (h₀ : absoluteKL ν (ρ 0) ≠ ∞)
    (ht : t ∈ Icc 0 T) :
    logPairing ν (ρ t) (ρ t) + σ / 2 * (totalFisher ρ w t).toReal + 1 / 2 ≤
      Real.exp (growth κ σ * t) *
        (logPairing ν (ρ 0) (ρ 0) + 1 / 2 + N * t * divergenceSize f) := by
  let G := fun s => entropyCeiling ρ w f κ (σ / 2) s + 1 / 2
  have ha := h.testing hσ he h₀ h.nonneg h.mass
  have hg : ContinuousOn G (Icc 0 T) :=
    (ha.continuousOn_ceiling hT he (kernelSplit_chosen hk hd) hF
      (h.finiteAt h₀ T (right_mem_Icc.mpr hT)).fisher (σ / 2)).add continuousOn_const
  have hc (s) (hs : s ∈ Icc 0 T) : FiniteEntropyDensity ν (ρ s) :=
    ⟨ae_of_all _ (h.nonneg s), h.mass s hs, (h.finiteAt h₀ s hs).entropy⟩
  have hm (s) (hs : s ∈ Icc 0 T) : logPairing ν (ρ s) (ρ s) + 1 / 2 ≤ G s :=
    add_le_add ((le_add_of_nonneg_right
      (mul_nonneg (half_pos hσ).le ENNReal.toReal_nonneg)).trans (reserve h h₀ hs)) le_rfl
  have hsub := Icc_subset_Icc_right (a := 0) ht.2
  refine (add_le_add (reserve h h₀ ht) le_rfl).trans (integral_gronwall (u := G) ht.1
    (growth_nonneg κ hσ) ((hg.mono hsub).intervalIntegrable_of_Icc ht.1) ?_)
  intro s hs
  have hs' := hsub hs
  have hdiv := budget hN he hσ hd ha hs' (h.finiteAt h₀ s hs').fisher hg hc hm
  have hext := (hF.external_cost h.measurable h.nonneg h.mass hs').trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs.2 (Nat.cast_nonneg N))
      (show 0 ≤ divergenceSize f from ENNReal.toReal_nonneg))
  exact arrange hdiv hext

end

end DivergenceEstimate

end JabinWang
