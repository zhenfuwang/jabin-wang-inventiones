import JabinWang.SkewWeakLimit
import JabinWang.CriticalTerms

/-!
# Changing both parts of the external drift in a weak balance
-/

namespace JabinWang

open MeasureTheory Filter Existence Finset
open Set (Icc Ioo Ioc Ico)
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Skew

variable {N d : ℕ} {T s τ σ : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Potential d} {L : System d E} {P : Initial N d} {v : Population N d T}
    {φ ψ : SpaceTime N d → ℝ}

variable {K δ : ℝ}

namespace Potential

variable (A : Potential d) (L : System d E) (P : Initial N d)

variable {F : Cell d → E} {G : ℕ → Cell d → E} {U : Ultrafilter ℕ}
    {q : ℕ → Population N d T} {B : ℕ → Potential d}

/-- Passage to the limit with a fixed initial law, an approximation in
the quadratic estimate for the ordinary field and an independent L¹
approximation of the skew potential. -/
theorem critical_equation (h : UniformFormApproximation F L.f L.e G)
    (hF : BoundedDivergence F L.f L.e) (h₀ : G 0 = L.F) (hT : 0 ≤ T) (hδ : 0 < δ)
    (hl : PopulationLimit U q v) (hU : (U : Filter ℕ) ≤ atTop)
    (he : ∀ n, ParticleEquation (B n) (density P (q n)) (L.vector (q n)) L.e (G n) L.κ L.σ T)
    (hq : ∀ n, (q n).FiniteCost ∧ Gradient (q n)) (hc : ∀ n, MomentControl P δ (q n))
    (hv : v.FiniteCost) (hg : Gradient v)
    (hb : A.Approximation B) (ha : GradientPairing U q) :
    ParticleEquation A (density P v) (L.vector v) L.e F L.κ L.σ T ∧
      WeakLimit U (fun n => density P (q n)) (density P v) (fun n => L.vector (q n))
        (L.vector v) B A G F L.e L.κ L.σ T := by
  have ht {φ : SpaceTime N d → ℝ} (hφ : MovingConfiguration φ) :=
    L.regular_limit h hF h₀ hT hδ hl hU hc hφ
  have hw : WeakLimit U (fun n => density P (q n)) (density P v) (fun n => L.vector (q n))
      (L.vector v) B A G F L.e L.κ L.σ T := by
    refine ⟨?_,?_,?_,?_,hb.current_limit L hU hl ha⟩
    · intro b hm
      simp only [density_law]
      exact hl.integral hm
    · intro i j b hm
      simp only [L.coordinate]
      exact hl _ (Observable.current (i,j) hm)
    · intro φ hφ
      simp only [density_law]
      exact (ht hφ).2
    intro φ hφ
    simp only [density_law]
    have hd := h.bounded 0
    rw [h₀] at hd
    exact L.interaction_limit hd hl hq hv hg hφ
  refine ⟨hw.equation he (fun n => ?_) (fun φ hφ => ?_)
    (fun _ hφ => A.entry_integrable L v hφ), hw⟩
  · rw [density_initial,density_initial]
  rw [density_law]
  exact (ht hφ).1

end Potential

end Skew

end

end JabinWang
