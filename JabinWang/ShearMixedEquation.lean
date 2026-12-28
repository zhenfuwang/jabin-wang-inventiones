import JabinWang.ShearMixedChange
import JabinWang.ShearVisitMajorants

/-!
# The limit equation for a shear and a varying background
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Concentration EnergyTest
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear

open Green

variable {m N : ℕ} {T σ θ s t A B C D : ℝ} {g u : Cell m → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {F H : Cell (m+1) → E} {f : Cell (m+1) → ℝ}
  {κ τ : KernelDistribution (m+1)} {K : Fin m → Cell (m+1) → ℝ}
  {p : State N m → ℝ} {ρ : ℝ → State N m → ℝ} {w : Fin N → Slab N m → E}
  {η : ℝ → ℝ} {μ : Measure (Slab N m)}

variable {V : Fin (m+1) → Cell (m+1) → ℝ} {G : ℕ → Cell (m+1) → E}

open Existence (System Population PopulationLimit Initial Test law region truncate
  truncate_measurable truncate_top density_initial density_law dx dx_moving moving_top
  MomentControl Gradient driftChange componentChange)

variable {P : Initial N (m+1)} {v : Population N (m+1) T}
  {φ : Slab N m → ℝ} {q : ℕ → Population N (m+1) T} {L : Ultrafilter ℕ}
  {δ : ℝ}

/-- The fixed residual of the zeroth background passes to the limit
by weak convergence. The two terms in the drift difference pass by
different estimates. -/
theorem mixed_equation (R : System (m+1) E)
    (ha : UniformFormApproximation H R.f R.e G) (hH : BoundedDivergence H R.f R.e)
    (hg : Measurable g) (h₀ : G 0 = R.F) (hT : 0 ≤ T) (hδ : 0 < δ)
    (hl : PopulationLimit L q v) (hL : (L : Filter ℕ) ≤ atTop)
    (he : ∀ n, CompactParticleEquation (Existence.density P (q n)) R.e
      (field R.e (truncate g n) + G n) R.κ R.σ T)
    (hq : ∀ n, (q n).FiniteCost ∧ Gradient (q n)) (hc : ∀ n, MomentControl P δ (q n))
    (hd : DominatedVisits q g) (hv : v.FiniteCost) (hw : Gradient v) :
    CompactParticleEquation (Existence.density P v) R.e (field R.e g + H) R.κ R.σ T := by
  dsimp only [CompactParticleEquation] at he ⊢
  intro φ hφ ht
  rw [density_law P v T,density_initial]
  let u : Test N (m+1) T := ⟨φ,hφ,ht.terminal⟩
  obtain ⟨hi,hu⟩ := hd.mixed_limit R.orthonormal ha hH hg hl hL hT hδ hc hφ
  rw [h₀] at hi hu
  have hr := hl _ (R.residual_observable P u)
  refine (R.change_iff P hv hw u hi).mp
    (tendsto_nhds_unique_of_eventuallyEq (hr.add hu) tendsto_const_nhds
      (Eventually.of_forall fun n => ?_))
  have hn := he n φ hφ ht
  rw [density_law P (q n) T,density_initial] at hn
  have hj := mixed_approx R.orthonormal ha hg hφ (q n) n
  rw [h₀] at hj
  exact (R.change_iff P (hq n).1 (hq n).2 u hj).mpr hn

end Shear

end

end JabinWang
