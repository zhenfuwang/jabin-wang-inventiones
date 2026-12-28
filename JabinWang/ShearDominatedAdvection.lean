import JabinWang.DominatedProjections
import JabinWang.ShearTransverseTheorem1
import JabinWang.ExistenceCriticalEquation

/-!
# Limits of singular longitudinal transport with varying transverse marginals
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

/-- Each label has its own common dominating measure. -/
def DominatedVisits (q : ℕ → Population N (m+1) T) (g : Cell m → ℝ) : Prop :=
  ∀ i, ∃ ν : Measure (Cell m), Integrable g ν ∧
    ∀ n, (law (q n) T).map (readSite i) ≤ ν

theorem advection_approx (hφ : MovingConfiguration φ) (hg : Measurable g)
    (v : Population N (m+1) T) (n : ℕ) :
    Integrable (advection (truncate g n) φ) (law v T) ∧
    (∫ z, advection (truncate g n) φ z ∂law v T) =
      ∑ i, ∫ z, truncate g n (readSite i z) * dx i 0 φ z ∂law v T := by
  have hu (i : Fin N) (_ : i ∈ Finset.univ) :
      Integrable (fun z => truncate g n (readSite i z) * dx i 0 φ z) (law v T) := by
    have ht : MemLp (fun z => truncate g n (readSite i z)) ⊤ (region N (m+1) T) :=
      memLp_top_of_bound ((truncate_measurable hg n).comp
        (readSite_continuous m i).measurable).aestronglyMeasurable (n:ℝ)
          (ae_of_all _ fun _ => Existence.truncate_bound _ _ _)
    exact Existence.integrable_law_top v le_rfl ((moving_top T (dx_moving hφ i 0)).mul' ht)
  exact ⟨integrable_finset_sum _ hu,integral_finset_sum _ hu⟩

theorem DominatedVisits.limit (hd : DominatedVisits q g)
    (hl : PopulationLimit L q v) (hL : (L : Filter ℕ) ≤ atTop)
    (hφ : MovingConfiguration φ) (hg : Measurable g) :
    Integrable (advection g φ) (law v T) ∧
    Tendsto (fun n => ∫ z, advection (truncate g n) φ z ∂law (q n) T) L
      (𝓝 (∫ z, advection g φ z ∂law v T)) := by
  choose ν hi he using hd
  have ht (i) := hl.dominated_truncations hL (readSite_continuous m i).measurable (he i)
    (moving_top T (dx_moving hφ i 0)) (dx_moving hφ i 0).smooth.continuous.measurable hg (hi i)
  have hj (i) (_ : i ∈ Finset.univ) := (ht i).1
  refine ⟨integrable_finset_sum _ hj,?_⟩
  have hn (n) := (advection_approx hφ hg (q n) n).2
  simp only [hn]
  unfold advection
  rw [integral_finset_sum _ hj]
  exact tendsto_finset_sum _ fun i _ => (ht i).2

end Shear

end

end JabinWang
