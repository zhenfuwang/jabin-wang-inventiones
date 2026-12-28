import JabinWang.ShearTransverseTransport
import JabinWang.ShearGeneralMoment

/-!
# The unit heat occupation as a common reference measure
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

theorem unit_transport (hp : FiniteEntropyDensity (base N m) p) (i : Fin N) :
    let ν := site i p
    let μ := heatMeasure ν 1 1
    IsFiniteMeasure μ ∧ μ ≪ torusVolume m ∧ Transport ν μ 1 1 1 := by
  let e := EuclideanSpace.basisFun (Fin (m+1)) ℝ
  obtain ⟨ρ,w,h⟩ := free_particle (Fin.pos i) e hp
  have hq := h.toProbabilityData
  have hx := (spectrum zero_le_one e.orthonormal (parallel_zero m) hq h.equation).visit_eq
    one_pos i
  have ht := visit_transport e.orthonormal (transverse_shear e.orthonormal 0)
    (parallel_zero m).transverse hq h.equation zero_le_one one_pos le_rfl i
  dsimp only
  rw [← site_congr h.initial_law,← hx]
  exact ⟨visit_finite hq le_rfl i,visit_ac _ _ _,by simpa using ht⟩

theorem transport_iff (he : Orthonormal ℝ e) (hF : TransverseField F e A)
    (hk : TransverseKernel κ K B) (hp : FiniteEntropyDensity (base N m) p)
    (hq : ProbabilityData ρ T) (h : CompactParticleEquation ρ e F κ σ T)
    (h₀ : ρ 0 =ᵐ[base N m] p) (hσ : 0 < σ) (hT : 0 < T)
    (hg : Integrable g (torusVolume m)) :
    (∀ i, Integrable g (visit ρ T i)) ↔ Admissible p g 1 1 := by
  apply forall_congr'
  intro i
  haveI := site_probability hp.nonneg hp.mass i
  haveI := visit_finite hq le_rfl i
  obtain ⟨hf,ha,ht⟩ := unit_transport hp i
  have hu := visit_transport he hF hk hq h hσ.le hT le_rfl i
  rw [site_congr h₀] at hu
  have hn := transport_bound_nonneg hF hk hT
  exact ⟨ht.transfer hu one_pos zero_le_one zero_le_one hσ hn hT.le ha (visit_ac _ _ _) hg,
    hu.transfer ht hσ hn hT.le one_pos zero_le_one zero_le_one (visit_ac _ _ _) ha hg⟩

/-- A common majorant for all particle laws with the given transverse
bounds. It depends only on the single initial marginal of the label. -/
theorem visit_comparison (m : ℕ) (hσ : 0 < σ) (hT : 0 < T) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ {N : ℕ} {p : State N m → ℝ},
      FiniteEntropyDensity (base N m) p → ∀ (i : Fin N) (μ : Measure (Cell m))
        [IsFiniteMeasure μ], μ ≪ torusVolume m →
        Transport (site i p) μ σ (A+B+T⁻¹) T →
        μ ≤ cover (heatMeasure (site i p) 1 1) C D := by
  obtain ⟨C,D,hC,hD,he⟩ := comparison_all m hσ
    (add_nonneg (add_nonneg hA hB) (inv_nonneg.mpr hT.le)) hT.le one_pos zero_le_one zero_le_one
  refine ⟨C,D,hC,hD,?_⟩
  intro N p hp i μ _ ha ht
  haveI := site_probability hp.nonneg hp.mass i
  obtain ⟨hf,hb,hu⟩ := unit_transport hp i
  exact he _ _ _ ha hb ht hu

end Shear

end

end JabinWang
