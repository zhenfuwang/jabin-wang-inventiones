import JabinWang.CurrentTraces
import JabinWang.ParticleSquare

/-!
# A Lebesgue space criterion for the endpoint current

Use the marginal score estimate on the square root of the speed.
In particular the bounded field hypothesis of Proposition 1 is sufficient.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {F : Cell d → E} {t M : ℝ}

/-- Integrability under the full particle law for a space-time observable
having uniformly bounded spatial L^(d+1) norms. -/
theorem ParticleTestingData.integrable_power (h : ParticleTestingData ρ w e F t)
    (ht : 0 ≤ t) (he : Orthonormal ℝ e) (hf : FisherData ρ w t)
    {g : ℝ × Cell d → ℝ} (hm : Measurable g)
    (hg : ∀ᵐ s ∂volume, CellLp (fun x => |g (s, x)|) M) (i : Fin N) :
    Integrable (fun z => g (timePosition i z)) (particleLaw (Measure.pi fun _ => torusVolume d) ρ t) := by
  haveI := particleLaw_finite h.measurable h.nonneg h.mass
  have hu := (h.coordinates he (right_mem_Icc.mpr ht) hf).1
  have hj := jointScore_particleSlice h.measurable h.nonneg
    (fisherGradient_of_joint h.measurable h.nonneg h.mass he h.fisher h.gradient) h.gradient
  let H := fun z => Real.sqrt |g z|
  have hH : Measurable H := by
    simpa only [H, Real.norm_eq_abs] using hm.norm.sqrt
  have heq (z) : H z ^ 2 = |g z| := Real.sq_sqrt (abs_nonneg _)
  have hb : ∀ᵐ s ∂volume, CellLp (fun x => H (s, x) ^ 2) M := by
    simp_rw [heq]
    exact hg
  obtain ⟨C, hC⟩ := particle_shiftSquare ht h.measurable h.nonneg h.mass i
    ((hu i).integrable (by norm_num)) hj hH hb
  have hx : Measurable (timePosition (X := Cell d) i) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  have hi := (integrable_map_measure (hH.pow_const 2).aestronglyMeasurable
    hx.aemeasurable).mp hC.zero.1
  apply (integrable_norm_iff (hm.comp hx).aestronglyMeasurable).mp
  simpa only [Function.comp_apply, heq, Real.norm_eq_abs] using hi

theorem ParticleTestingData.current_of_memLp (h : ParticleTestingData ρ w e F t)
    (ht : 0 ≤ t) (he : Orthonormal ℝ e) (hf : FisherData ρ w t)
    (hF : StronglyMeasurable F) (hp : ∀ b : Fin d → ℤ, Function.Periodic F (fun j => (b j : ℝ)))
    (hi : MemLp F ((d + 1 : ℕ) : ℝ≥0∞) (torusVolume d)) : ParticleCurrent ρ F t := by
  let M := (eLpNorm (fun x => ‖F x‖) ((d + 1 : ℕ) : ℝ≥0∞) (torusVolume d)).toReal
  have hb : CellLp (fun x => ‖F x‖) M :=
    ⟨hF.norm.measurable, fun b x => congrArg norm (hp b x), hi.norm, le_rfl⟩
  intro i
  have hx : Measurable (fun z : ℝ × (Fin N → Cell d) => z.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  apply (integrable_norm_iff (hF.comp_measurable hx).aestronglyMeasurable).mp
  exact h.integrable_power ht he hf (hF.norm.measurable.comp measurable_snd)
    (M := M) (ae_of_all _ fun _ => by simpa using hb) i

end JabinWang
