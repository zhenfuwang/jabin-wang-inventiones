import JabinWang.ShearTransverseBudget
import JabinWang.GreenComparisonAll

/-!
# Comparison of the occupations of weak particle solutions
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

theorem visit_finite (hp : ProbabilityData ρ T) (hs : s ≤ T) (i : Fin N) :
    IsFiniteMeasure (visit ρ s i) := by
  haveI := hp.spacetime_finite hs
  unfold visit
  infer_instance

theorem visit_mass (hp : ProbabilityData ρ T) (hs : 0 ≤ s) (hst : s ≤ T) (i : Fin N) :
    (visit ρ s i).real univ = s := by
  rw [measureReal_def,visit,Measure.map_apply (readSite_continuous m i).measurable
    MeasurableSet.univ,preimage_univ,hp.spacetime_mass hst,ENNReal.toReal_ofReal hs]

theorem transport_bound_nonneg (hF : TransverseField F e A) (hk : TransverseKernel κ K B)
    (hs : 0 < s) : 0 ≤ A+B+s⁻¹ :=
  add_nonneg (add_nonneg hF.nonneg hk.nonneg) (inv_pos.mpr hs).le

/-- Compact testing suffices at the full horizon and at every
positive prefix. The same initial marginal occurs throughout. -/
theorem visit_transport (he : Orthonormal ℝ e)
    (hF : TransverseField F e A) (hk : TransverseKernel κ K B)
    (hp : ProbabilityData ρ T) (h : CompactParticleEquation ρ e F κ σ T)
    (hσ : 0 ≤ σ) (hs : 0 < s) (hst : s ≤ T) (i : Fin N) :
    Transport (site i (ρ 0)) (visit ρ s i) σ (A+B+s⁻¹) s :=
  ⟨(visit_mass hp hs.le hst i).le,
    fun _ hu hn => (transverse_budget he hF hk hp h hσ hs hst i hu hn).1,
    fun _ hu hn => (transverse_budget he hF hk hp h hσ hs hst i hu hn).2⟩

theorem visit_extend_of_transport (he : Orthonormal ℝ e)
    (hF : TransverseField F e A) (hk : TransverseKernel κ K B)
    (hp : ProbabilityData ρ T) (h : CompactParticleEquation ρ e F κ σ T)
    (hσ : 0 < σ) (hs : 0 < s) (hst : s ≤ T) (i : Fin N)
    (hg : Integrable g (torusVolume m)) (hi : Integrable g (visit ρ s i)) :
    Integrable g (visit ρ T i) := by
  have hT := hs.trans_le hst
  haveI := visit_finite hp hst i
  haveI := visit_finite hp le_rfl i
  haveI := site_probability hp.initial.1 hp.initial.2 i
  exact (visit_transport he hF hk hp h hσ.le hT le_rfl i).transfer
    (visit_transport he hF hk hp h hσ.le hs hst i) hσ (transport_bound_nonneg hF hk hT) hT.le
    hσ (transport_bound_nonneg hF hk hs) hs.le (visit_ac _ _ _) (visit_ac _ _ _) hg hi

end Shear

end

end JabinWang
