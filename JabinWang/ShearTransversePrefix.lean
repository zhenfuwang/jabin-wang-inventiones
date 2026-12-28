import JabinWang.ShearTransverseBounds

/-!
# Availability of an initial interval with integrable particle current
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

theorem current_some_prefix (hT : 0 < T) (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hF : StronglyMeasurable F) (hp : ProbabilityData ρ T)
    (h : CompactParticleEquation ρ e F κ σ T) :
    ∃ s ∈ Ioo 0 T, ParticleCurrent ρ F s := by
  obtain ⟨q,hv,hn,hq⟩ := hp.version
  obtain ⟨u,hu,hut⟩ := exists_between hT
  have hc := (((h.congr hv).current hv.measurable' hn (fun t _ => hq t)).restrict
    hu.le hut).integrable_field hv.measurable' hn hF
    (norm_le_sum_abs_inner_of_expansion e.orthonormal (fun v => by
      simpa only [real_inner_comm v] using (e.sum_repr' v).symm))
  obtain ⟨s,hs,hs'⟩ := (Measure.dense_of_ae (ae_imp_of_ae_restrict hc)).exists_mem_open
    isOpen_Ioo (nonempty_Ioo.mpr hu)
  refine ⟨s,⟨hs'.1,hs'.2.trans hut⟩,?_⟩
  unfold ParticleCurrent
  rw [hv.law (hs'.2.trans hut).le]
  exact hs (Ioo_subset_Icc_self hs')

omit [InnerProductSpace ℝ E] in
theorem bounded_current (hp : ProbabilityData ρ T) (hH : StronglyMeasurable H)
    (hb : ∀ᵐ x ∂torusVolume (m+1), ‖H x‖ ≤ A) : ParticleCurrent ρ H T := by
  haveI := hp.spacetime_finite le_rfl
  intro i
  have hx : StronglyMeasurable (fun z : Slab N m => H (z.2 i)) :=
    hH.comp_measurable (show Measurable (fun z : Slab N m => z.2 i) by fun_prop)
  have hz := particleLaw_spatial_ae (P := fun x => ‖H x‖ ≤ A) ρ T i hb
  exact Integrable.of_bound hx.aestronglyMeasurable A hz

theorem TransverseField.of_top (he : Orthonormal ℝ e)
    (hH : MemLp H ∞ (torusVolume (m+1))) :
    ∃ A : ℝ, TransverseField H e A ∧ ∀ᵐ x ∂torusVolume (m+1), ‖H x‖ ≤ A := by
  have hb : ∀ᵐ x ∂torusVolume (m+1), ‖H x‖ₑ ≤ eLpNorm H ∞ (torusVolume (m+1)) := by
    rw [eLpNorm_exponent_top]
    exact ae_le_eLpNormEssSup
  have hm : ∀ᵐ x ∂torusVolume (m+1), ‖H x‖ ≤ (eLpNorm H ∞ (torusVolume (m+1))).toReal := by
    filter_upwards [hb] with x hx
    simpa only [toReal_enorm'] using ENNReal.toReal_mono hH.2.ne hx
  exact ⟨_,of_bound he ENNReal.toReal_nonneg hm,hm⟩

theorem shear_current_iff (hH : ParticleCurrent ρ H T) :
    ParticleCurrent ρ (field e g + H) T ↔ ParticleCurrent ρ (field e g) T := by
  refine ⟨fun h i => ?_,fun h i => (h i).add (hH i)⟩
  have he := (h i).sub (hH i)
  simpa only [Pi.sub_def,Pi.add_apply,add_sub_cancel_right] using he

end Shear

end

end JabinWang
