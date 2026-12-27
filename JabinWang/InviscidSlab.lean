import JabinWang.InviscidScore
import JabinWang.GradientSlab

/-!
# The weak particle gradient on strict prefixes

Finite initial entropy and positive particle diffusion give the joint
gradient on almost every prefix. The original representative of the
particle law is retained.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {e : Fin d → E}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {f D : Cell d → ℝ} {τ s t : ℝ}

theorem probability_prefix (hp : ProbabilityData ρ t) (hs : s ≤ t) :
    ProbabilityData ρ s :=
  ⟨hp.measurable, hp.initial,
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs) hp.probability⟩

theorem EnergyPath.slabs (h : EnergyPath ρ w f D τ t) (hg : DiffusiveGradient ρ w e τ t)
    (he : Orthonormal ℝ e) (hτ : 0 < τ) (h0 : absoluteKL (jointVolume N d) (ρ 0) ≠ ∞) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), GradientSlab ρ w e s := by
  obtain ⟨hd, hm⟩ := hg hτ
  have hf : ∀ᵐ s ∂volume.restrict (Icc 0 t), FisherData ρ w s := by
    filter_upwards [h.dissipation, hm, ae_restrict_mem measurableSet_Icc] with s hs hms hst
    exact hs.fisher hτ h.toProbabilityData h0 hst.2 hms
  obtain ⟨q, hv, hp, hn⟩ := h.toProbabilityData.version
  have hq : ∀ᵐ s ∂volume.restrict (Icc 0 t), FisherData q w s := by
    filter_upwards [hf, ae_restrict_mem measurableSet_Icc] with s hs hst
    exact hs.congr_density (hv.on_prefix hst.2)
  have hj := (hd.congr hv).slices hv.measurable' hp (fun s _ => hn s) he hq
  have hj' : ∀ᵐ s ∂volume.restrict (Icc 0 t), JointGradient ρ w e s :=
    (hj.and hv.agree).mono fun _ ha => ha.1.congr_density ha.2.symm
  filter_upwards [hf, ae_restrict_mem measurableSet_Icc] with s hs hst
  exact ⟨probability_prefix h.toProbabilityData hst.2, hs,
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hst.2) hj'⟩

end JabinWang.Inviscid
