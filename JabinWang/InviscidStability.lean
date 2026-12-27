import JabinWang.InviscidComparisonLimit
import JabinWang.ReferenceUniqueness
import JabinWang.InitialRelative

/-!
# Stability and uniqueness through Theorem 2, including zero diffusion
-/

namespace JabinWang

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {d N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {T t σ τ c b : ℝ} {r u s v : ℝ → Cell d → ℝ} {κ : KernelDistribution d}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {P Q : Set ℝ}
  {ρ q : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ} {ν : ℕ → ℝ}

namespace Inviscid

variable {K : Fin d → Cell d → ℝ} {D : Cell d → ℝ}
  {A L M U G R M' U' G' : ℝ}
  {w : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell d) → E}

/-- The two bounds use different coefficients. When τ = σ = 0 the
quadratic one reduces to pure exponential stability in relative entropy. -/
structure Stability (u v : ℝ → Cell d → ℝ) (M U G R σ τ T : ℝ) : Prop where
  linear : ∀ t ∈ Icc 0 T, densityKL (torusVolume d) (u t) (v t) ≤
    ENNReal.ofReal (Real.exp (M * R * t)) * (densityKL (torusVolume d) (u 0) (v 0) +
      ENNReal.ofReal (M * (1 + R * t) * |σ - τ|))
  quadratic : (τ = 0 → σ = 0) → ∀ t ∈ Icc 0 T, densityKL (torusVolume d) (u t) (v t) ≤
    ENNReal.ofReal (Real.exp (U * R * t)) * (densityKL (torusVolume d) (u 0) (v 0) +
      ENNReal.ofReal (mismatch σ τ * G ^ 2 * t))

theorem Stability.same (h : Stability u v M U G R τ τ T) (ht : t ∈ Icc 0 T) :
    densityKL (torusVolume d) (u t) (v t) ≤
      ENNReal.ofReal (Real.exp (U * R * t)) * densityKL (torusVolume d) (u 0) (v 0) := by
  simpa [mismatch] using h.quadratic id t ht

theorem Stability.unique (h : Stability u v M U G R τ τ T)
    (hu : ReferenceVersion r u T c) (hv : ReferenceVersion s v T b)
    (hT : 0 ≤ T) (h0 : r 0 =ᵐ[torusVolume d] s 0) : EqOn u v (Icc 0 T) := by
  intro t ht
  have hb := h.same ht
  rw [hu.initial_distance hv,hu.initial_zero hv hT h0,mul_zero] at hb
  exact (hu.kl_zero_iff hv.toTraceReference ht).mp (le_antisymm hb (zero_le _))

theorem ClosedFamily.stability_of_particles
    (hu : ClosedFamily r u e F f K D A L c M' U' G' τ T)
    (hv : ClosedFamily s v e F f K D A L b M U G σ T)
    (hT : 0 < T) (hp : ∀ N, 0 < N → 0 ≤ ν N) (hν : Tendsto ν atTop (𝓝 τ))
    (hsol : ∀ N, 0 < N → WeakSolution (ρ N) (w N) e F f K D A (ν N) T)
    (h0 : Tendsto (fun N => particleKL (torusVolume d) (ρ N 0) (r 0)) atTop (𝓝 0)) :
    Stability u v M U G (A + L) σ τ T := by
  have hρ (N) (hN : 0 < N) := (hsol N hN).toProbabilityData
  have hi := hu.reference.change_limit hT.le hv.reference hρ h0
  have hx (N) (hN : 0 < N) : ∃ q : ℝ → (Fin N → Cell d) → ℝ,
      (∀ t x, 0 ≤ q t x) ∧ (∀ t ∈ Icc 0 T, (∫ x, q t x ∂jointVolume N d) = 1) ∧
      (particleKL (torusVolume d) (ρ N 0) (r 0) ≠ ∞ →
        ClosedFlow (ρ N) q (w N) e F f K D A L (ν N) T) := by
    by_cases hf : particleKL (torusVolume d) (ρ N 0) (r 0) ≠ ∞
    · have ha := (hu.reference.finite_iff hT.le hN (hρ N hN).initial.1 (hρ N hN).initial.2).mp hf
      obtain ⟨q,hq⟩ := hu.select hN (hp N hN) (hsol N hN) ha
      exact ⟨q,hq.solution.nonneg,hq.solution.mass,fun _ => hq⟩
    obtain ⟨q,_,hn,hm⟩ := (hρ N hN).version
    exact ⟨q,hn,fun t _ => hm t,fun h => (hf h).elim⟩
  choose! q hn hm hq using hx
  have he : ∀ᶠ N in atTop,
      ClosedBounds (ρ N) (q N) r u M' U' G' (A + L) τ (ν N) T ∧
      ClosedBounds (ρ N) (q N) s v M U G (A + L) σ (ν N) T := by
    filter_upwards [eventually_gt_atTop 0,h0.eventually (gt_mem_nhds ENNReal.zero_lt_top)]
      with N hN hf
    exact ⟨hu.bounds hN (hp N hN) (hq N hN hf.ne),hv.bounds hN (hp N hN) (hq N hN hf.ne)⟩
  have hl (t) (ht : t ∈ Icc 0 T) := (hu.reference.logDensity ht).change_limit
    (hv.reference.logDensity ht) (fun N hN => ae_of_all _ (hn N hN t))
    (fun N hN => hm N hN t ht) (ClosedBounds.convergence ht hν h0 (he.mono fun _ h => h.1))
  constructor
  · intro t ht
    obtain ⟨_,hB,hb⟩ := ClosedBounds.linear_comparison ht hν hi (he.mono fun _ h => h.2)
    rw [hu.reference.initial_distance hv.reference]
    exact le_of_tendsto_of_tendsto (hl t ht) hB hb
  · intro hz t ht
    rw [hu.reference.initial_distance hv.reference]
    exact ClosedBounds.quadratic_limit ht hν hi (he.mono fun _ h => h.2) hz (hl t ht)

end Inviscid

end JabinWang
