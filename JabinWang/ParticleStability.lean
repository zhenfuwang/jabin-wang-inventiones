import JabinWang.QuadraticLimit
import JabinWang.TraceComparison
import JabinWang.Theorem1Quadratic

/-!
# Entropy stability for two reference solutions via a common particle flow
-/

namespace JabinWang

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {d N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {T t σ τ c b : ℝ} {r u s v : ℝ → Cell d → ℝ} {κ : KernelDistribution d}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {P Q : Set ℝ}
  {ρ q : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ} {ν : ℕ → ℝ}

theorem ReferenceVersion.change_limit (hT : 0 ≤ T)
    (hu : ReferenceVersion r u T c) (hv : ReferenceVersion s v T b)
    (hρ : ∀ N, 0 < N → ProbabilityData (ρ N) T)
    (h0 : Tendsto (fun N => particleKL (torusVolume d) (ρ N 0) (r 0)) atTop (𝓝 0)) :
    Tendsto (fun N => particleKL (torusVolume d) (ρ N 0) (s 0)) atTop
      (𝓝 (densityKL (torusVolume d) (r 0) (s 0))) := by
  have h₁ : u 0 =ᵐ[torusVolume d] r 0 := ae_restrict_of_ae hu.initial
  have h₂ : v 0 =ᵐ[torusVolume d] s 0 := ae_restrict_of_ae hv.initial
  rw [← densityKL_congr h₁ h₂]
  have hi : Tendsto (fun N => particleKL (torusVolume d) (ρ N 0) (u 0)) atTop (𝓝 0) :=
    h0.congr (fun _ => particleKL_congr (ae_eq_refl _) h₁.symm)
  have hz := left_mem_Icc.mpr hT
  have hl := (hu.logDensity hz).change_limit (hv.logDensity hz)
    (fun N hN => (hρ N hN).initial.1) (fun N hN => (hρ N hN).initial.2) hi
  exact hl.congr fun _ => particleKL_congr (ae_eq_refl _) h₂

/-- Compare two reference flows through any sequence of entropy solutions
that is initially entropically chaotic for the first. No symmetry is used.
The quadratic viscosity cost uses the limiting particle diffusion τ. -/
theorem QuadraticTheorem1.stability_of_particles
    (hu : QuadraticTheorem1 r u e F f κ T τ c P)
    (hv : QuadraticTheorem1 s v e F f κ T σ b Q)
    (hT : 0 < T) (hτ : 0 < τ)
    (hp : ∀ N, 0 < N → 0 < ν N) (hν : Tendsto ν atTop (𝓝 τ))
    (hsol : ∀ N, 0 < N → EntropySolution (ρ N) e F f κ (ν N) T)
    (h0 : Tendsto (fun N => particleKL (torusVolume d) (ρ N 0) (r 0)) atTop (𝓝 0)) :
    ∀ t ∈ Icc 0 T, densityKL (torusVolume d) (u t) (v t) ≤
      stabilityBound κ τ σ b (FirstOrder.size s T) t
        (densityKL (torusVolume d) (r 0) (s 0)) := by
  have hρ (N) (hN : 0 < N) := (hsol N hN).choose_spec.toProbabilityData
  have hi := hu.toReferenceVersion.change_limit hT.le hv.toReferenceVersion hρ h0
  choose! q w hq hw hcl he htr using
    (fun N (hN : 0 < N) => hu.estimate hN (hp N hN) (hsol N hN))
  have ha : ∀ᶠ N in atTop, QuadraticEstimate (ρ N) (q N) r u κ T τ (ν N) c :=
    (eventually_gt_atTop 0).mono he
  have hb : ∀ᶠ N in atTop, QuadraticEstimate (ρ N) (q N) s v κ T σ (ν N) b := by
    filter_upwards [eventually_gt_atTop 0,h0.eventually (gt_mem_nhds ENNReal.zero_lt_top)]
      with N hN hf
    obtain ⟨q', _, hq', _, _, he', _⟩ := hv.estimate hN (hp N hN) (hsol N hN)
    exact (htr N hN hf.ne).compare_quadratic hN (hρ N hN) hv.toReferenceVersion hq'
      hv.toReferenceVersion he'
  intro t ht
  have hl := QuadraticEstimate.convergence ht hτ hν h0 ha
  have hm := (hu.logDensity ht).change_limit (hv.logDensity ht)
    (fun N hN => ae_of_all _ ((hcl N hN).nonneg t)) (fun N hN => (hcl N hN).mass t ht) hl
  obtain ⟨B,hB,hle⟩ := QuadraticEstimate.comparison ht hτ hν hi hb
  exact le_of_tendsto_of_tendsto hm hB hle

end JabinWang
