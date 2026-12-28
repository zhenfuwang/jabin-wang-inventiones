import JabinWang.ShearOccupationTrace
import JabinWang.ShearSiteBound
import JabinWang.ShearNonexistence

/-!
# Obstructions for arbitrary diffusivity and the inviscid improvement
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

variable {a b r δ : ℝ}

theorem SiteBound.occupation (hb : SiteBound F (power a)) (hT : 0 < T)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E) (hF : StronglyMeasurable F)
    (hp : ProbabilityData ρ T) (h : CompactParticleEquation ρ e F κ σ T) :
    ∃ s ∈ Ioo 0 T, Occupation ρ s a := by
  obtain ⟨s,hs,hu⟩ := hb.prefix hT e hF (power_measurable m a) hp h
  exact ⟨s,hs,fun i => (visit_integrable ρ s i (power_measurable m a)).mp (hu i)⟩

theorem SiteBound.moment (hb : SiteBound F (power a))
    (ha : 2 < a) (hm : a ≤ m) (hT : 0 < T)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E) (hF : StronglyMeasurable F)
    (ht : TransverseField F e A) (hk : TransverseKernel κ K B)
    (hp : ProbabilityData ρ T) (h : CompactParticleEquation ρ e F κ σ T) :
    InitialMoment (ρ 0) (a-2) := by
  have hm' : 0 < m := Nat.cast_pos (α := ℝ) |>.mp (by linarith)
  obtain ⟨s,hs,hu⟩ := hb.occupation hT e hF hp h
  rw [show a-2 = 2*((a-2)/2) by ring]
  exact occupation_trace hm' (by linarith) (by linarith) (.inr ⟨by linarith,by linarith⟩)
    e.orthonormal ht hk hp h hs.1 hs.2.le hu

theorem SiteBound.inviscid (hb : SiteBound F (power a))
    (ha : 1 < a) (hm : 0 < m) (hT : 0 < T)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E) (hF : StronglyMeasurable F)
    (ht : TransverseField F e A) (hk : TransverseKernel κ K B)
    (hp : ProbabilityData ρ T) (h : CompactParticleEquation ρ e F κ 0 T) :
    InitialMoment (ρ 0) (a-1) := by
  obtain ⟨s,hs,hu⟩ := hb.occupation hT e hF hp h
  rw [show a-1 = 2*((a-1)/2) by ring]
  exact occupation_trace hm (by linarith) (by linarith) (.inl rfl)
    e.orthonormal ht hk hp h hs.1 hs.2.le hu

theorem SiteBound.no_flow (hb : SiteBound F (power a)) (ha : 2 < a) (hm : a ≤ m)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E) (hF : StronglyMeasurable F)
    (ht : TransverseField F e A) (hk : TransverseKernel κ K B)
    (hi : ¬ InitialMoment p (a-2)) : NoFlow e F κ p := by
  intro T hT σ ρ h₀ hp h
  exact hi ((hb.moment ha hm hT e hF ht hk hp h).congr h₀)

end Shear

end

end JabinWang
