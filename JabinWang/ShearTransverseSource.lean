import JabinWang.ShearTransverseInteraction

/-!
# The observed generator from compact particle tests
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

def observedGenerator (e : Fin (m+1) → E) (F : Cell (m+1) → E) (K : Fin m → Cell (m+1) → ℝ)
    (σ : ℝ) (i : Fin N) (u : Cell m → ℝ) (z : Slab N m) :=
  σ * lap u (readSite i z) + along i u (external e F i) z + along i u (transverseRow K i) z

theorem observed_source (he : Orthonormal ℝ e) (hk : TransverseKernel κ K B)
    (hp : ProbabilityData ρ T) (h : CompactParticleEquation ρ e F κ σ T)
    (i : Fin N) (hu : PeriodicTest u) :
    Inviscid.CutoffSource ρ (fun z => u (readSite i z)) (observedGenerator e F K σ i u) T := by
  haveI := hp.spacetime_finite le_rfl
  intro η hη
  obtain ⟨hi,heq⟩ := h _ (probe_moving hu hη.smooth i) (hη.product _)
  obtain ⟨hj,hj'⟩ := hk.interaction he hu hη.smooth.continuous i ρ T
  rw [hj',← integral_add hi hj] at heq
  have hd : (fun z => regularParticleTest e F σ (probe i u η) z +
      along i u (transverseRow K i) z * η z.1) =
      fun z => u (readSite i z) * deriv η z.1 + observedGenerator e F K σ i u z * η z.1 := by
    funext z
    rw [regular_probe F e σ hu hη.smooth,observedGenerator]
    ring
  rw [← hd]
  exact ⟨hi.add hj,heq⟩

theorem observed_error (hF : TransverseField F e A) (hk : TransverseKernel κ K B)
    (σ : ℝ) (i : Fin N) (u : Cell m → ℝ) (ρ : ℝ → State N m → ℝ) (T : ℝ) :
    ∀ᵐ z ∂particleLaw (base N m) ρ T,
      |observedGenerator e F K σ i u z - σ * lap u (readSite i z)| ≤
        (A+B) * Green.slope u (readSite i z) := by
  filter_upwards [particleLaw_spatial_ae ρ T i hF.bound] with z hz
  unfold observedGenerator
  rw [add_assoc,add_sub_cancel_left,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (along_bound i u (V := external e F i) hz)
    (along_bound i u fun j => hk.row_bound i j z))

end Shear

end

end JabinWang
