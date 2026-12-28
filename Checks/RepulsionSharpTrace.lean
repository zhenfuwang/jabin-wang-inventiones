import Checks.RepulsionObserved
import JabinWang.VersionErrors
import JabinWang.JointUniqueness

/-!
# Sharp estimates for time traces and almost every original time
-/

namespace JabinWang
namespace Checks.Repulsion

open MeasureTheory Set Finset Real RepulsivePotential
open scoped ENNReal RealInnerProductSpace ContDiff

variable {N d : ℕ} {σ T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E}


open PeriodicFlow

variable {j : Fin d} {F : Cell d → E} {τ : KernelDistribution d}
  {μ ν : ℝ → (Fin N → Cell d) → ℝ} {v : Fin N → ℝ × (Fin N → Cell d) → E}

/-- Statements about a single joint law, invariant under spatial null changes. -/
structure SharpSlice (p : (Fin N → Cell d) → ℝ) (σ T t : ℝ) : Prop where
  exchangeable : ExchangeableDensity (torusVolume d) p
  singleton : ∀ a : Fin 1 ↪ Fin N,
    marginalDensity (torusVolume d) a p =ᵐ[base 1 d] fun _ => 1
  particle : 1 < N →
    let H := particleKL (torusVolume d) p (fun _ => 1)
    ENNReal.ofReal (lowerRate σ * (min t 1)^2 / N) ≤ H ∧
      H ≤ ENNReal.ofReal (upperRate σ * (min t 1)^2 / N)
  marginal : 1 < N → ∀ k, 0 < k → ∀ b : Fin k ↪ Fin N,
    let q := marginalDensity (torusVolume d) b p
    let l := eLpNorm (q - productDensity k (fun _ => 1)) 1 (base k d)
    let D := ∫ x, (q x - 1)^2 ∂base k d
    let H := absoluteKL (base k d) q
    let a := scale N k t
    ENNReal.ofReal (linearLower σ T * a) ≤ l ∧ l ≤ ENNReal.ofReal (linearUpper T * a) ∧
    ENNReal.ofReal (lowerRate σ * a^2) ≤ H ∧ H ≤ ENNReal.ofReal D ∧ D ≤ (linearUpper T * a)^2

theorem SharpEvolution.slice (h : SharpEvolution μ σ T) (hs : s ∈ Icc 0 T)
    {p : (Fin N → Cell d) → ℝ} (he : p =ᵐ[base N d] μ s) : SharpSlice p σ T s := by
  refine ⟨(h.exchangeable s hs).congr he.symm,fun a =>
    (marginalDensity_congr a he).trans (h.singleton s hs a),fun hn => ?_,fun hn k hk b => ?_⟩
  · dsimp only
    rw [particleKL_congr he (ae_eq_refl _)]
    exact h.particle hn s hs
  · have hm := marginalDensity_congr b he
    have hl := eLpNorm_congr_ae (hm.sub (ae_eq_refl (productDensity k (fun _ => 1)))) (p := 1)
    have hd := integral_congr_ae (hm.fun_comp (fun r => (r-1)^2))
    simp only [Function.comp_apply] at hd
    have hh : absoluteKL (base k d) (marginalDensity (torusVolume d) b p) =
        absoluteKL (base k d) (marginalDensity (torusVolume d) b (μ s)) :=
      densityKL_congr hm (ae_eq_refl _)
    dsimp only
    rw [hl,hh,hd]
    exact h.marginal hn s hs k hk b

theorem SharpEvolution.congr (h : SharpEvolution μ σ T) (ht : 0 ≤ T)
    (he : ∀ s ∈ Icc 0 T, ν s =ᵐ[base N d] μ s) : SharpEvolution ν σ T := by
  have hi := he 0 (left_mem_Icc.mpr ht)
  have hv := (ae_restrict_mem (μ := volume) measurableSet_Icc).mono fun _ hs => he _ hs
  have ha {s} (hs : s ∈ Icc 0 T) := h.slice hs (he s hs)
  refine ⟨hi.trans h.initial,(particleKL_congr hi (ae_eq_refl _)).trans h.initial_entropy,
    fun _ hs => (ha hs).exchangeable,fun _ hs => (ha hs).singleton,
    fun hn _ hs => (ha hs).particle hn,fun hn _ hs => (ha hs).marginal hn,
    fun hn k hk hle => ?_⟩
  have hx : essentialMarginalError k ν (fun _ _ => 1) T =
      essentialMarginalError k μ (fun _ _ => 1) T :=
    essSup_congr_ae (hv.mono fun _ hs => marginalError_congr k hs (ae_eq_refl _))
  dsimp only
  rw [interval_error_congr he,hx]
  exact h.interval hn _ hk hle

/-- The raw input is controlled at a common full-measure set of times,
simultaneously for every marginal. Every essential trace is controlled. -/
structure SharpTraces (ρ : ℝ → (Fin N → Cell d) → ℝ) (σ T : ℝ) : Prop where
  almost_everywhere : ∀ᵐ t ∂volume.restrict (Icc 0 T), SharpSlice (ρ t) σ T t
  limit : ∀ ν, JointLimit ρ ν T → SharpEvolution ν σ T
  cluster : ∀ ν r B, ClosedTraces ρ ν r T B → SharpEvolution ν σ T
  essential : 1 < N → ∀ k, 0 < k → k ≤ N →
    let D := essentialMarginalError k ρ (fun _ _ => 1) T
    ENNReal.ofReal (linearLower σ T * scale N k T) ≤ D ∧
    D ≤ ENNReal.ofReal (linearUpper T * scale N k T)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem SharpEvolution.traces (h : SharpEvolution μ σ T) (ht : 0 < T)
    (ha : Identifies ρ μ w v T) : SharpTraces ρ σ T := by
  refine ⟨?_,fun _ hl => h.congr ht.le (hl.unique ha.limit ht),
    fun _ _ _ hu => h.congr ht.le (fun _ hs => ha.traces hu hs),fun hn k hk hle => ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc,ha.version.agree] with s hs he
    exact h.slice hs he
  · obtain ⟨he,hl,hu⟩ := h.interval hn k hk hle
    dsimp only
    rw [ha.version.essential_error le_rfl,← he]
    exact ⟨hl,hu⟩

end Checks.Repulsion

end JabinWang
