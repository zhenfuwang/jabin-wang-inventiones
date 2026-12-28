import JabinWang.ShearTransverseTransport
import JabinWang.ShearTransversePrefix

/-!
# Terminal current for a shear with bounded transverse motion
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

/-- An already integrable background may have a large or unbounded
longitudinal component. Only the added shear needs an extension
argument. No entropy or gradient bound is used. -/
theorem transverse_current (hT : 0 < T) (hσ : 0 < σ)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hH : TransverseField H e A) (hk : TransverseKernel κ K B)
    (hg : Measurable g) (hi : Integrable g (torusVolume m))
    (hh : StronglyMeasurable H) (hc : ParticleCurrent ρ H T)
    (hp : ProbabilityData ρ T) (h : CompactParticleEquation ρ e (field e g + H) κ σ T) :
    ParticleCurrent ρ (field e g + H) T := by
  have hf : StronglyMeasurable (field e g) :=
    (hg.comp (transverse_preserving m).measurable).stronglyMeasurable.smul stronglyMeasurable_const
  obtain ⟨s,hs,hu⟩ := current_some_prefix hT e (hf.add hh) hp h
  have hc' : ParticleCurrent ρ H s := fun i =>
    (hc i).mono_measure (particleLaw_mono _ _ hs.2.le)
  have hx := (visit_current ρ s e.orthonormal hg).mp ((shear_current_iff hc').mp hu)
  rw [shear_current_iff hc,visit_current _ _ e.orthonormal hg]
  exact fun i => visit_extend_of_transport e.orthonormal (hH.add_shear e.orthonormal g)
    hk hp h hσ hs.1 hs.2.le i hi (hx i)

theorem transverse_current_top (hT : 0 < T) (hσ : 0 < σ)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E) (hk : TransverseKernel κ K B)
    (hg : Measurable g) (hi : Integrable g (torusVolume m))
    (hH : StronglyMeasurable H) (hb : MemLp H ∞ (torusVolume (m+1)))
    (hp : ProbabilityData ρ T) (h : CompactParticleEquation ρ e (field e g + H) κ σ T) :
    ParticleCurrent ρ (field e g + H) T := by
  obtain ⟨A,ha,hb'⟩ := TransverseField.of_top e.orthonormal hb
  exact transverse_current hT hσ e ha hk hg hi hH (bounded_current hp hH hb') hp h

end Shear

end

end JabinWang
