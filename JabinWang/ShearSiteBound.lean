import JabinWang.ShearTransversePrefix
import JabinWang.ShearTransportHeat
import JabinWang.ShearTrace

/-!
# Observables controlled by the full particle velocity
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

/-- A pointwise affine bound on a transverse observable by the norm
of the actual velocity. This allows an unbounded longitudinal
background if there is no significant cancellation. -/
def SiteBound (F : Cell (m+1) → E) (g : Cell m → ℝ) : Prop :=
  ∃ C D : ℝ, ∀ᵐ x ∂torusVolume (m+1), ‖g (transverse x)‖ ≤ C + D * ‖F x‖

theorem SiteBound.of_top (he : Orthonormal ℝ e) (hb : MemLp H ⊤ (torusVolume (m+1)))
    (g : Cell m → ℝ) : SiteBound (field e g + H) g := by
  obtain ⟨A,_,ha⟩ := TransverseField.of_top he hb
  refine ⟨A,1,ha.mono fun x hx => ?_⟩
  rw [← norm_field he g x,Pi.add_apply,one_mul,add_comm]
  simpa only [add_sub_cancel_right] using
    (norm_sub_le (field e g x + H x) (H x)).trans (add_le_add le_rfl hx)

omit [InnerProductSpace ℝ E] in
theorem SiteBound.dominates (hf : SiteBound F g) (hl : Dominates g a) :
    SiteBound F (power a) := by
  obtain ⟨C,D,hh⟩ := hf
  obtain ⟨R,hr⟩ := hl
  refine ⟨|R| * (1+C),|R| * D,?_⟩
  filter_upwards [hh,(transverse_preserving m).quasiMeasurePreserving.ae hr] with x hx hy
  rw [Real.norm_of_nonneg (power_nonneg _ _)]
  refine hy.trans ((mul_le_mul (le_abs_self R) (add_le_add (le_refl (1:ℝ)) hx)
    (by positivity) (abs_nonneg R)).trans_eq ?_)
  ring

theorem SiteBound.prefix (hb : SiteBound F g) (hT : 0 < T)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E) (hF : StronglyMeasurable F)
    (hg : Measurable g) (hp : ProbabilityData ρ T) (h : CompactParticleEquation ρ e F κ σ T) :
    ∃ s ∈ Ioo 0 T, ∀ i : Fin N, Integrable g (visit ρ s i) := by
  obtain ⟨s,hs,hi⟩ := current_some_prefix hT e hF hp h
  let μ := particleLaw (base N m) ρ s
  haveI : IsFiniteMeasure μ := hp.spacetime_finite hs.2.le
  obtain ⟨C,D,hb⟩ := hb
  refine ⟨s,hs,fun i => (visit_integrable ρ s i hg).mpr ?_⟩
  have hI : Integrable (fun z : Slab N m => F (z.2 i)) μ := hi i
  have hu : Integrable (fun z : Slab N m => C + D * ‖F (z.2 i)‖) μ :=
    (integrable_const C).add (hI.norm.const_mul D)
  have hv : ∀ᵐ z ∂μ, ‖g (transverse (z.2 i))‖ ≤ C + D * ‖F (z.2 i)‖ :=
    particleLaw_spatial_ae ρ s i (P := fun x => ‖g (transverse x)‖ ≤ C + D * ‖F x‖) hb
  exact hu.mono' (hg.comp (readSite_continuous m i).measurable).aestronglyMeasurable hv

theorem SiteBound.necessary (hb : SiteBound F g) (hT : 0 < T) (hσ : 0 < σ)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E) (hF : StronglyMeasurable F)
    (ht : TransverseField F e A) (hk : TransverseKernel κ K B)
    (hg : Measurable g) (hi : Integrable g (torusVolume m))
    (hp : FiniteEntropyDensity (base N m) p)
    (hq : ProbabilityData ρ T) (h : CompactParticleEquation ρ e F κ σ T)
    (h₀ : ρ 0 =ᵐ[base N m] p) : Admissible p g 1 1 := by
  obtain ⟨s,hs,hu⟩ := hb.prefix hT e hF hg hq h
  exact (transport_iff e.orthonormal ht hk hp hq h h₀ hσ hT hi).mp fun i =>
    visit_extend_of_transport e.orthonormal ht hk hq h hσ hs.1 hs.2.le i hi (hu i)

end Shear

end

end JabinWang
