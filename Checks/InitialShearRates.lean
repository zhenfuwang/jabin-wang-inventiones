import Checks.InitialShearUnrestricted
import Checks.InitialShearBounds
import JabinWang.InitialInequality

/-!
# Marginal estimates for the shear with unrestricted interactions
-/

namespace JabinWang
namespace Checks.InitialShear

open MeasureTheory Set Real PeriodicFlow
open scoped ENNReal Topology RealInnerProductSpace

variable {N k : ℕ} {T σ s : ℝ}
  {ρ : ℝ → (Fin N → Cell 2) → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)}

open Existence Repulsion Filter

variable {μ : ℝ → Config N 2 → ℝ}
  {v : Fin N → SpaceTime N 2 → EuclideanSpace ℝ (Fin 2)}

/-- The interaction is arbitrary, and the viscosity can approach the
reference diffusivity from either side at rate N^(-1/2). All the
bounds include both endpoints of the time interval. -/
theorem unrestricted_rates {κ : KernelDistribution 2} {τ : ℕ → ℝ} {θ S : ℝ}
    (hT : 0 < T) (hσ : 0 < σ) (hθ : 0 < θ) (hS : 0 ≤ S)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hl : ∀ N, 0 < N → θ ≤ τ N) (hdiff : ∀ N, 0 < N → (σ - τ N) ^ 2 ≤ S / N) :
    ∃ (P : ∀ N, ℝ → Config N 2 → ℝ) (C : ℝ), 0 ≤ C ∧ ∀ N, 0 < N →
      (∃ w, Proposition1Solution (initial N 1) (P N) w shearBasis (shearField singularProfile)
        0 κ (τ N) (τ N) T) ∧
      (∀ i, Current (P N) T i) ∧
      intervalKL (P N) (fun _ _ => 1) T ≤ ENNReal.ofReal (C / N) ∧
      ∀ k, 0 < k → intervalMarginalError k (P N) (fun _ _ => 1) T ≤
        ENNReal.ofReal (Real.sqrt (2 * k * C) / Real.sqrt N) := by
  have hF := (singularShear_current 1).1
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hτ (N) (hn : 0 < N) := hθ.trans_le (hl N hn)
  obtain ⟨q,P,h⟩ := theorem1_family_from_initial_of_multiplier
    (p := fun N => initial N (1 : Fin 2)) hT hσ one_pos e hk hd hF
    (FieldMultiplier.of_absolute e hF potential)
    (uniform_reference 2 T) (unrestricted_reference hT σ hk hd) hτ
    (fun _ hn => (finite hn _).1.nonneg) (fun _ hn => (finite hn _).1.mass)
    (fun _ hn => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (finite hn _).2)
  let G := FirstOrder.size (fun (_ : ℝ) (_ : Cell 2) => (1 : ℝ)) T
  let A := FirstOrder.quadraticGrowth κ θ 1 G
  let C := quadraticRateConstant (1 - log 2) S A ((2 : ℕ) * (G / 1)) θ T
  have hC : 0 ≤ C := quadraticRateConstant_nonneg bias_nonneg hS
    (FirstOrder.quadraticGrowth_nonneg _ hθ _ _) hθ hT.le
  refine ⟨P,C,hC,fun n hn => ?_⟩
  have hi := kl hn (1 : Fin 2)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hn)] at hi
  obtain ⟨ha,hb⟩ := h.rate hn hθ (hl n hn) bias_nonneg hS hi (hdiff n hn)
  obtain ⟨hx,hy⟩ := h.continuous_estimates continuousOn_const n
  obtain ⟨w,hw⟩ := h.solution n hn
  exact ⟨⟨w,hw⟩, weak_current hT (hτ n hn) hk hd hw.toCompactEntropySolution hw.initial_law,
    hx.trans_le ha,fun k hk' => (hy k).trans_le (hb (symmetric _ _) k hk')⟩

end Checks.InitialShear

end JabinWang
