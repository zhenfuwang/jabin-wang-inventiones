import JabinWang.JFA.ReferenceEquation
import JabinWang.JFA.Theorem2

/-!
# Theorems 1 and 2 from the distributional equations

The weak and strong solutions are tested with the same second-order
operator. The comparison needs no separate assumptions on flux growth,
admissibility of logarithmic tests, or continuity in time.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {d : ℕ} {e : OrthonormalBasis (Fin d) ℝ V}
  {dx dv : Measure V} [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure]
  {q : ℝ → Phase V → ℝ} {K : V → V → V} {X : Point V → V} {S : ℝ → Phase V → V}
  {σ T δ θ M t : ℝ}
  (hK : BoundedForce K M)
  (hq : VlasovReference (dx.prod dv) K e q X S σ T δ θ)

include hK hq

section Vlasov
variable {p : ℝ → Phase V → ℝ} {U : ℝ → Phase V → V}
  (h : VlasovData (dx.prod dv) K e p U σ T)
include h

theorem theorem1_pde (ht : t ∈ Icc 0 T) :
    densityKL (dx.prod dv) (p t) (q t) ≤
      ENNReal.ofReal (Real.exp (rate M δ θ * t)) * densityKL (dx.prod dv) (p 0) (q 0) :=
  theorem1_extended hK (hq.strong hK) (hq.continuity hK) hq.mass hq.exponential
    (h.weak hK hq.positive.le) h.entropy ht

theorem uniqueness_pde (h0 : p 0 =ᵐ[dx.prod dv] q 0) :
    ∀ t ∈ Icc 0 T, p t =ᵐ[dx.prod dv] q t :=
  weak_strong_uniqueness hK (hq.strong hK) (hq.continuity hK) hq.mass hq.exponential
    (h.weak hK hq.positive.le) h.entropy h0

end Vlasov

section Particles
variable (hz : ∀ a, K a a = 0)
include hz

theorem theorem2_pde_finite {N : ℕ} {p : ℝ → (Fin N → Phase V) → ℝ}
    {U : ℝ → (Fin N → Phase V) → Fin N → V} (hn : 0 < N)
    (h : LiouvilleData (dx.prod dv) K e p U σ T)
    (h0 : particleKL (dx.prod dv) (p 0) (q 0) ≠ ∞) (ht : t ∈ Icc 0 T) :
    particleKL (dx.prod dv) (p t) (q t) ≠ ∞ ∧
      (particleKL (dx.prod dv) (p t) (q t)).toReal + 2 / N ≤ Real.exp (rate M δ θ * t) *
        ((particleKL (dx.prod dv) (p 0) (q 0)).toReal + 2 / N) :=
  theorem2_finite_equal hK hz (hq.strong hK) (hq.continuity hK) hq.mass hq.exponential
    hn (h.weak hK hq.positive.le hn) h.entropy h0 ht

theorem theorem2_pde {p : ∀ N : ℕ, ℝ → (Fin N → Phase V) → ℝ}
    {U : ∀ N : ℕ, ℝ → (Fin N → Phase V) → Fin N → V} {τ : ℕ → ℝ}
    (h : ∀ᶠ N in atTop, LiouvilleData (dx.prod dv) K e (p N) (U N) (τ N) T)
    (ht : Tendsto τ atTop (𝓝 σ))
    (h0 : Tendsto (fun N => particleKL (dx.prod dv) (p N 0) (q 0)) atTop (𝓝 0))
    (hvan : σ = 0 → VanishingData (dx.prod dv) p S T) :
    Chaos (dx.prod dv) p q T :=
  theorem2 hK hz (hq.strong hK) (hq.continuity hK) hq.mass hq.exponential
    ((h.and (eventually_gt_atTop 0)).mono fun _ hN => hN.1.weak hK hq.positive.le hN.2)
    (h.mono fun _ hN => hN.entropy) ht h0 hvan

end Particles
end
end JabinWang.JFA
