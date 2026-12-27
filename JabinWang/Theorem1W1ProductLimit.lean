import JabinWang.Theorem1W1Product
import JabinWang.EmpiricalChaos
import JabinWang.InviscidProductFamily

/-!
# Propagation of chaos for the constructed particle family
-/

namespace JabinWang

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {d N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {T t σ τ c b : ℝ} {r u s v : ℝ → Cell d → ℝ} {κ : KernelDistribution d}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {P Q : Set ℝ}
  {ρ q : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ} {ν : ℕ → ℝ}
  {B C θ H S : ℝ} {w : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell d) → E}

open Inviscid

namespace W1ProductFamily

variable (h : W1ProductFamily ρ w r v e F f κ T σ c B C ν)
include h

theorem symmetric (hn : 0 < N) (ht : t ∈ Icc 0 T) :
    ExchangeableDensity (torusVolume d) (ρ N t) :=
  (h.particle N hn).symmetric (productDensity_exchangeable _ _ _) t ht

theorem symmetry (N : ℕ) (hn : 0 < N) : ExchangeableOn (ρ N) T :=
  (ae_restrict_mem measurableSet_Icc).mono fun _ ht => h.symmetric hn ht

theorem initial_limit : Tendsto (fun N => particleKL (torusVolume d) (ρ N 0) (r 0))
    atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hn using (h.initialKL N hn).symm

theorem limit (hlim : Tendsto ν atTop (𝓝 σ)) :
    Tendsto (fun N => intervalKL (ρ N) v T) atTop (𝓝 0) ∧
    (∀ k, 0 < k → Tendsto (fun N => intervalMarginalError k (ρ N) v T) atTop (𝓝 0)) ∧
    Tendsto (fun N => intervalEmpiricalRisk (ρ N) v T) atTop (𝓝 0) ∧
    Tendsto (fun N => essentialEmpiricalRisk (ρ N) r T) atTop (𝓝 0) := by
  have hu := h.toSelectedFamily.tendsto hlim h.initial_limit
  exact ⟨hu.1, hu.2 h.symmetry, h.toSelectedFamily.empirical_tendsto hlim h.initial_limit⟩

theorem rate (hθ : 0 < θ) (hν : ∀ N, 0 < N → θ ≤ ν N) (hS : 0 ≤ S)
    (hdiff : ∀ N, 0 < N → (σ - ν N) ^ 2 ≤ S / N) :
    let G := FirstOrder.size r T
    let A := FirstOrder.quadraticGrowth κ θ c G
    let L := quadraticRateConstant 0 S A (d * (G / c)) θ T
    ∀ N, 0 < N → intervalKL (ρ N) v T ≤ ENNReal.ofReal (L / N) ∧
      ∀ k, 0 < k → intervalMarginalError k (ρ N) v T ≤
        ENNReal.ofReal (Real.sqrt (2 * k * L) / Real.sqrt N) := by
  intro G A L N hn
  have hu := h.toSelectedFamily.quadratic_rate hθ hν (H := 0) le_rfl hS
    (fun n hi => (h.initialKL n hi).trans_le (zero_le _)) hdiff N hn
  exact ⟨hu.1, hu.2 (h.symmetry N hn)⟩

end W1ProductFamily

end JabinWang
