import JabinWang.ExistenceCriticalDrift
import JabinWang.ExistenceSystemLimit
import JabinWang.ExistenceEquation

/-!
# Stability of the compact equation under a uniform form bound
-/

namespace JabinWang
noncomputable section

namespace Existence

open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace ContDiff

variable {N d : ℕ} {T K C ε : ℝ} {U : Ultrafilter ℕ} {v : Population N d T}
  {q : ℕ → Population N d T} {b g : SpaceTime N d → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d} {σ : ℝ}
  {P : Initial N d} {φ : SpaceTime N d → ℝ} {w : Fin N → SpaceTime N d → E}

variable {e : Fin d → E} {G : ℕ → Cell d → E} {H : Cell d → E}

namespace System

variable (L : System d E) {δ : ℝ}

/-- The reference system supplies a continuous residual. A second
field enters only through its integral against the derivative of the test. -/
theorem change_iff (P : Initial N d) (hv : v.FiniteCost) (hg : Gradient v) (u : Test N d T)
    (hi : Integrable (driftChange F L.F L.e u.val) (law v T)) :
    L.residual P u v + (∫ z, driftChange F L.F L.e u.val z ∂law v T) = 0 ↔
      Integrable (regularParticleTest L.e F L.σ u.val) (law v T) ∧
      (∫ z, regularParticleTest L.e F L.σ u.val z ∂law v T) +
        particleInteraction (law v T) L.κ L.e u.val +
        (∫ x, P.p x * u.val (0,x) ∂base N d) = 0 := by
  have hz := (L.regular_law hv hg u.moving).1
  rw [residual,L.generator_integral hv hg u.moving,
    funext (regular_change F L.F L.e L.σ u.val),integral_add hz hi]
  have perm {a b c d : ℝ} : a + (b + c) + d = 0 ↔ b + d + c + a = 0 := by
    rw [show a + (b + c) + d = b + d + c + a by ring]
  exact perm.trans (and_iff_right (hz.add hi)).symm

/-- In this passage to the limit the fields may fail to converge in
the multiplier norm. The shifted estimates control the varying current. -/
theorem critical_equation (h : UniformFormApproximation F L.f L.e G)
    (hF : BoundedDivergence F L.f L.e) (h₀ : G 0 = L.F) (hT : 0 ≤ T) (hδ : 0 < δ)
    (hl : PopulationLimit U q v) (hU : (U : Filter ℕ) ≤ atTop)
    (he : ∀ n, CompactParticleEquation (density P (q n)) L.e (G n) L.κ L.σ T)
    (hq : ∀ n, (q n).FiniteCost ∧ Gradient (q n)) (hc : ∀ n, MomentControl P δ (q n))
    (hv : v.FiniteCost) (hg : Gradient v) :
    CompactParticleEquation (density P v) L.e F L.κ L.σ T := by
  dsimp only [CompactParticleEquation] at he ⊢
  intro φ hφ ht
  rw [density_law P v T,density_initial]
  let u : Test N d T := ⟨φ,hφ,ht.terminal⟩
  obtain ⟨hi,ha⟩ := UniformDrift.driftChange_limit h hF hl hU hT hδ hc hφ
  rw [h₀] at hi ha
  have hr := hl _ (L.residual_observable P u)
  refine (L.change_iff P hv hg u hi).mp
    (tendsto_nhds_unique_of_eventuallyEq (hr.add ha) tendsto_const_nhds
      (Eventually.of_forall fun n => ?_))
  have hn := he n φ hφ ht
  rw [density_law P (q n) T,density_initial] at hn
  have hj := (UniformDrift.driftChange_approx h hφ (q n) n).1
  rw [h₀] at hj
  exact (L.change_iff P (hq n).1 (hq n).2 u hj).mpr hn

end System

end Existence

end

end JabinWang
