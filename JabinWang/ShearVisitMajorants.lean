import JabinWang.ShearDominatedAdvection

/-!
# Uniform domination of projected laws along particle approximations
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

theorem dominated_visits (hT : 0 < T) (hσ : 0 < σ)
    (he : Orthonormal ℝ e) (hk : TransverseKernel κ K B) (hg : Speed g)
    (ha : ∀ n, TransverseField (G n) e A)
    (hi : Admissible P.p g 1 1) (hp : ∀ n, ProbabilityData (Existence.density P (q n)) T)
    (hc : ∀ n, CompactParticleEquation (Existence.density P (q n))
      e (field e (truncate g n) + G n) κ σ T) : DominatedVisits q g := by
  have hf : FiniteEntropyDensity (base N m) P.p :=
    ⟨P.nonneg,P.mass,(absoluteKL_formula P.nonneg P.mass).1.mp P.finite⟩
  obtain ⟨C,D,_,_,h⟩ := visit_comparison m hσ hT (ha 0).nonneg hk.nonneg
  intro i
  refine ⟨_,cover_integrable hg.integrable (hi i) C D,fun n => ?_⟩
  haveI := visit_finite (hp n) le_rfl i
  have ht := visit_transport he ((ha n).add_shear he (truncate g n)) hk (hp n)
    (hc n) hσ.le hT le_rfl i
  rw [density_initial] at ht
  have hu := h hf i _ (visit_ac _ _ _) ht
  rwa [visit,density_law] at hu

theorem DominatedVisits.integrable (hd : DominatedVisits q g) (hl : PopulationLimit L q v)
    (i : Fin N) : Integrable g ((law v T).map (readSite i)) := by
  obtain ⟨ν,hi,he⟩ := hd i
  exact hi.mono_measure (hl.projection_le (readSite_continuous m i).measurable he)

end Shear

end

end JabinWang
