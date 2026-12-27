import JabinWang.CurrentTraces
import JabinWang.AbsolutePotential

/-!
# Integrable external flux from a bounded divergence potential

A scalar majorant for the field may depend on a single coordinate and
only be integrable in that coordinate. The argument uses the spatial
score of the observed particle and requires no symmetry in the labels.
-/

namespace JabinWang
open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {F : Cell d → E} {f k : Cell d → ℝ} {t C : ℝ}

theorem particleLaw_spatial_ae (ρ : ℝ → (Fin N → Cell d) → ℝ) (t : ℝ)
    (i : Fin N) {P : Cell d → Prop} (h : ∀ᵐ x ∂torusVolume d, P x) :
    ∀ᵐ z ∂particleLaw (Measure.pi fun _ => torusVolume d) ρ t, P (z.2 i) :=
  (withDensity_absolutelyContinuous _ _).ae_le (Measure.quasiMeasurePreserving_snd.ae
    ((measurePreserving_eval (fun _ : Fin N => torusVolume d) i).quasiMeasurePreserving.ae h))

theorem CoordinateScore.spatial {μ : Measure (ℝ × (Fin N → Cell d))}
    (h : CoordinateScore μ w e) (i : Fin N) :
    SpatialScore μ (fun z => z.2 i) (fun j z => ⟪w i z, e j⟫) := by
  intro j ψ hψ
  let g := ψ ∘ (Prod.snd : ℝ × Cell d → Cell d)
  have he (z : ℝ × Cell d) : spacePartial j g z = cellPartial j ψ z.2 := by
    unfold spacePartial g
    rw [fderiv_comp z (hψ.1.differentiable (by simp) z.2) differentiableAt_snd,
      fderiv_snd, ContinuousLinearMap.comp_apply]
    rfl
  simpa only [he, timePosition, g, Function.comp_apply] using
    h i j g (hψ.1.comp contDiff_snd) (fun a z => hψ.2 a z.2)

theorem ParticleTestingData.integrable_potential (h : ParticleTestingData ρ w e F t)
    (ht : 0 ≤ t) (he : Orthonormal ℝ e) (hf : FisherData ρ w t)
    (hm : Measurable k) (hi : Integrable k (torusVolume d))
    (hp : ∀ b : Fin d → ℤ, Function.Periodic k (fun i => (b i : ℝ)))
    (ha : AbsolutePotential k) (i : Fin N) :
    Integrable (fun z => k (z.2 i)) (particleLaw (Measure.pi fun _ => torusVolume d) ρ t) := by
  haveI := particleLaw_finite h.measurable h.nonneg h.mass
  obtain ⟨hu, hw⟩ := (hf.gradient (right_mem_Icc.mpr ht) h.measurable h.nonneg h.mass he
    h.gradient).score h.measurable h.nonneg
  refine ha.integrable (H := fun j z => ⟪densityScore ρ w i z, e j⟫) hm hi hp
    ((measurable_pi_apply i).comp measurable_snd)
    (fun hP => particleLaw_spatial_ae ρ t i (ae_restrict_of_ae hP)) ?_ ?_
  · exact fun j => ((hu i).integrable (by norm_num)).inner_const (𝕜 := ℝ) (e j)
  · intro j ψ hψ
    simpa only [one_mul] using hw.spatial i j ψ hψ

theorem ParticleTestingData.current_of_majorant (h : ParticleTestingData ρ w e F t)
    (ht : 0 ≤ t) (he : Orthonormal ℝ e) (hf : FisherData ρ w t)
    (hF : StronglyMeasurable F) (hm : Measurable k) (hi : Integrable k (torusVolume d))
    (hp : ∀ b : Fin d → ℤ, Function.Periodic k (fun i => (b i : ℝ)))
    (ha : AbsolutePotential k) (hb : ∀ᵐ x ∂torusVolume d, ‖F x‖ ≤ |k x| + C) :
    ParticleCurrent ρ F t := by
  haveI := particleLaw_finite h.measurable h.nonneg h.mass
  intro i
  have hk := h.integrable_potential ht he hf hm hi hp ha i
  have hx : Measurable (fun z : ℝ × (Fin N → Cell d) => z.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hg : Integrable (fun z => |k (z.2 i)| + C)
      (particleLaw (Measure.pi fun _ => torusVolume d) ρ t) :=
    hk.abs.add (integrable_const C)
  apply hg.mono' (hF.comp_measurable hx).aestronglyMeasurable
  exact particleLaw_spatial_ae ρ t i (P := fun x => ‖F x‖ ≤ |k x| + C) hb

theorem ParticleTestingData.current_of_absolute (e : OrthonormalBasis (Fin d) ℝ E)
    (h : ParticleTestingData ρ w e F t) (ht : 0 ≤ t) (hf : FisherData ρ w t)
    (hF : BoundedDivergence F f e) (ha : AbsolutePotential (fun x => ‖F x‖)) :
    ParticleCurrent ρ F t := by
  have hn := norm_le_sum_abs_inner_of_expansion e.orthonormal (fun v => by
    simpa only [real_inner_comm v] using (e.sum_repr' v).symm)
  have hi := hF.distributional.tests.integrable_norm measurable_id hF.measurable hn
  exact h.current_of_majorant ht e.orthonormal hf hF.measurable hF.measurable.norm.measurable hi
    (fun a x => congrArg norm (hF.periodic a x)) ha (C := 0) (ae_of_all _ fun x => by simp)

end JabinWang
