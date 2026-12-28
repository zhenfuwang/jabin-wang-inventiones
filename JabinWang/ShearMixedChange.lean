import JabinWang.ShearDominatedAdvection

/-!
# Passing a shear and a critical background to the limit together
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

theorem change_add_shear (he : Orthonormal ℝ e) (g : Cell m → ℝ)
    (H F : Cell (m+1) → E) (φ : Slab N m → ℝ) :
    driftChange (field e g + H) F e φ = driftChange H F e φ + advection g φ := by
  funext z
  simp only [Pi.add_apply,driftChange,advection,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs (j : Fin (m+1)) (x) :
      componentChange (field e g + H) F e j x =
        componentChange H F e j x + fieldComponent (field e g) e j x := by
    simp only [componentChange,fieldComponent,Pi.add_apply,inner_add_left]
    ring
  simp only [hs,add_mul,Finset.sum_add_distrib]
  refine congrArg (_ + ·) ?_
  rw [Fin.sum_univ_succ,field_first he]
  simp only [field_other he (Fin.succ_ne_zero _),zero_mul,Finset.sum_const_zero,add_zero]
  rfl

theorem mixed_approx (he : Orthonormal ℝ e) (hh : UniformFormApproximation H f e G)
    (hg : Measurable g) (hφ : MovingConfiguration φ) (v : Population N (m+1) T) (n : ℕ) :
    Integrable (driftChange (field e (truncate g n) + G n) (G 0) e φ) (law v T) := by
  rw [change_add_shear he]
  exact (Existence.UniformDrift.driftChange_approx hh hφ v n).1.add
    (advection_approx hφ hg v n).1

theorem DominatedVisits.mixed_limit (hd : DominatedVisits q g) (he : Orthonormal ℝ e)
    (hh : UniformFormApproximation H f e G) (hH : BoundedDivergence H f e)
    (hg : Measurable g) (hl : PopulationLimit L q v) (hL : (L : Filter ℕ) ≤ atTop)
    (hT : 0 ≤ T) (hδ : 0 < δ) (hc : ∀ n, MomentControl P δ (q n))
    (hφ : MovingConfiguration φ) :
    Integrable (driftChange (field e g + H) (G 0) e φ) (law v T) ∧
    Tendsto (fun n => ∫ z, driftChange (field e (truncate g n) + G n) (G 0) e φ z ∂law (q n) T)
      L (𝓝 (∫ z, driftChange (field e g + H) (G 0) e φ z ∂law v T)) := by
  obtain ⟨hi,ht⟩ :=
    Existence.UniformDrift.driftChange_limit hh hH hl hL hT hδ hc hφ
  obtain ⟨hj,hs⟩ := hd.limit hl hL hφ hg
  simp only [change_add_shear he]
  refine ⟨hi.add hj,?_⟩
  rw [integral_add' hi hj]
  refine (ht.add hs).congr' (Eventually.of_forall fun n => ?_)
  exact (integral_add' (Existence.UniformDrift.driftChange_approx hh hφ (q n) n).1
    (advection_approx hφ hg (q n) n).1).symm

end Shear

end

end JabinWang
