import JabinWang.SingleParticleTrace
import JabinWang.TangentField

/-!
# The scalar weak gradient and Fisher integrability
-/

namespace JabinWang

open MeasureTheory Set Filter Inviscid
open scoped ENNReal Topology ContDiff RealInnerProductSpace

namespace SingleParticle

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {κ : KernelDistribution d} {F : Cell d → E} {f g : Cell d → ℝ}
  {ρ : ℝ → (Fin 1 → Cell d) → ℝ} {φ : ℝ × Cell d → ℝ}
  {σ T s : ℝ} {w : Fin 1 → ℝ × (Fin 1 → Cell d) → E}

noncomputable def slab (d : ℕ) (s : ℝ) : Measure (ℝ × Cell d) :=
  (volume.restrict (Ioc 0 s)).prod (torusVolume d)

def insertPoint : (ℝ × Cell d) ≃ᵐ (ℝ × (Fin 1 → Cell d)) :=
  (MeasurableEquiv.refl ℝ).prodCongr point.symm

theorem slab_preserving (d : ℕ) (s : ℝ) :
    MeasurePreserving (insertPoint (d := d)) (slab d s)
      ((volume.restrict (Ioc 0 s)).prod (jointVolume 1 d)) :=
  (MeasurePreserving.id _).prod (embed_preserving d)

def gradient (w : Fin 1 → ℝ × (Fin 1 → Cell d) → E) (z : ℝ × Cell d) : E :=
  w 0 (z.1,embed z.2)

theorem weak (h : JointGradient ρ w e s) (j : Fin d) :
    TorusPartial (density ρ s) (fun x => ⟪gradient w (s,x),e j⟫) j := by
  intro ψ hψ
  have hv := h 0 j _ (hψ.at_label 0)
  change (∫ x, ρ s x * jointPartial 0 j (fun y : Fin 1 → Cell d => ψ (y 0)) x
      ∂jointVolume 1 d) = -(∫ x, ⟪w 0 (s,x), e j⟫ * ψ (x 0) ∂jointVolume 1 d) at hv
  rw [integral,integral] at hv
  simp only [hψ.partial_at_label] at hv
  exact (neg_eq_iff_eq_neg.mp hv.symm)

theorem weak_slices {θ : ℝ} {u : (Fin 1 → Cell d) → ℝ}
    (he : Orthonormal ℝ e) (h : Proposition1Solution u ρ w e F f κ θ σ T) :
    ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ j, TorusPartial (density ρ s)
      (fun x => ⟪gradient w (s,x),e j⟫) j := by
  have ha := h.gradient.slices h.measurable h.nonneg h.mass he
    ((ae_restrict_mem measurableSet_Icc).mono fun _ hs => (h.nine _ hs).1.fisher)
  exact ha.mono fun _ hs => weak hs

/-- The value on the vacuum set is fixed in the weak gradient. -/
structure ScalarFisher (r : ℝ → Cell d → ℝ) (G : ℝ × Cell d → E) (s : ℝ) : Prop where
  measurable : AEStronglyMeasurable G (slab d s)
  vacuum : ∀ᵐ z ∂slab d s, r z.1 z.2 = 0 → G z = 0
  integrable : Integrable (fun z => ‖G z‖ ^ 2 / r z.1 z.2) (slab d s)

omit [InnerProductSpace ℝ E] in
theorem scalar_fisher (h : FisherData ρ w s) : ScalarFisher (density ρ) (gradient w) s := by
  have hp := slab_preserving d s
  exact ⟨(h.measurable 0).comp_quasiMeasurePreserving hp.quasiMeasurePreserving,
    hp.quasiMeasurePreserving.ae (h.vacuum 0), hp.integrable_comp_of_integrable (h.fisher 0)⟩

omit [InnerProductSpace ℝ E] in
theorem fisher_eq (s : ℝ) :
    (∑ i, ∫ z, ‖w i z‖ ^ 2 / ρ z.1 z.2 ∂(volume.restrict (Ioc 0 s)).prod (jointVolume 1 d)) =
      ∫ z, ‖gradient w z‖ ^ 2 / density ρ z.1 z.2 ∂slab d s := by
  rw [Fin.sum_univ_one]
  exact ((slab_preserving d s).integral_comp' (fun z => ‖w 0 z‖ ^ 2 / ρ z.1 z.2)).symm

end SingleParticle

end JabinWang
