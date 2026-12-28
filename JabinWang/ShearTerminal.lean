import JabinWang.ShearExtension
import JabinWang.Proposition1Closed

/-!
# Recovery of the terminal current from the weak equation alone
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Waves Concentration
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

variable {δ s t : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {g : Cell m → ℝ}

variable {κ : KernelDistribution (m+1)} {η : ℝ → ℝ} {u : Cell m → ℝ}
  {ρ : ℝ → State N m → ℝ}

variable {p : State N m → ℝ} {w : Fin N → Slab N m → E}

variable {q : ℝ → State N m → ℝ}

theorem terminal_current (hT : 0 < T) (hσ : 0 < σ)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E) (ha : Parallel κ)
    (hg : Measurable g) (hi : Integrable g (torusVolume m))
    (hp : ProbabilityData ρ T) (h : CompactParticleEquation ρ e (field e g) κ σ T) :
    ParticleCurrent ρ (field e g) T := by
  have hF : StronglyMeasurable (field e g) :=
    (hg.comp (transverse_preserving m).measurable).stronglyMeasurable.smul stronglyMeasurable_const
  obtain ⟨q,hv,hn,hq⟩ := hp.version
  obtain ⟨u,hu,hut⟩ := exists_between hT
  have hc := (((h.congr hv).current hv.measurable' hn (fun t _ => hq t)).restrict
    hu.le hut).integrable_field hv.measurable' hn hF
    (norm_le_sum_abs_inner_of_expansion e.orthonormal (fun v => by
      simpa only [real_inner_comm v] using (e.sum_repr' v).symm))
  obtain ⟨s,hs,hs'⟩ := (Measure.dense_of_ae (ae_imp_of_ae_restrict hc)).exists_mem_open
    isOpen_Ioo (nonempty_Ioo.mpr hu)
  have hst := (hs'.2.trans hut).le
  refine (spectrum hT.le e.orthonormal ha hp h).current_extend hσ hs'.1 hst
    e.orthonormal hg hi ?_
  unfold ParticleCurrent
  rw [hv.law hst]
  exact hs (Ioo_subset_Icc_self hs')

/-- A matching heat evolution measures the entire cost of the
external drift, including for solutions obtained by other methods. -/
theorem Spectrum.required (hq : Spectrum q σ T) (hT : 0 < T) (hσ : 0 < σ)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E) (ha : Parallel κ)
    (hg : Measurable g) (hi : Integrable g (torusVolume m))
    (hp : ProbabilityData ρ T) (h : CompactParticleEquation ρ e (field e g) κ σ T)
    (h₀ : ∀ i, site i (ρ 0) = site i (q 0)) : ∀ i, Integrable g (visit q T i) := by
  have hv := (visit_current ρ T e.orthonormal hg).mp (terminal_current hT hσ e ha hg hi hp h)
  have he := (spectrum hT.le e.orthonormal ha hp h).visits hq h₀ (right_mem_Icc.mpr hT.le)
  intro i
  rw [← he i]
  exact hv i

/-- For an actual entropy solution no multiplier condition on the
external speed is needed for selection on the closed interval. -/
theorem selection (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E) (hk : NegSobolev κ)
    (hd : NegSobolev (kernelDiv κ)) (ha : Parallel κ)
    (hg : Measurable g) (hi : Integrable g (torusVolume m))
    (hF : BoundedDivergence (field e g) 0 e)
    (h : CompactEntropySolution ρ w e (field e g) 0 κ σ T)
    (h₀ : absoluteKL (base N m) (ρ 0) ≠ ⊤) :
    ∃ q, ParticleVersion ρ q T ∧ ClosedEntropySolution q w e (field e g) 0 κ σ T ∧
      (∃ B, ClosedTraces ρ q (fun _ _ => 1) T (fun _ => B)) ∧
      ParticleCurrent q (field e g) T ∧ JointLimit q q T ∧
      ∀ s ∈ Icc 0 T, ParticleEquationAt q q e (field e g) κ σ s := by
  obtain ⟨q,hv,hq,B,ht⟩ := h.selection hN hT hσ e hk hd hF h₀
  have hv' : ParticleVersion q q T :=
    ⟨hq.measurable,hq.measurable,ae_eq_refl _,ae_of_all _ fun _ => ae_eq_refl _⟩
  have ht' := hv.closed ht
  have hq₀ := hv.initial_absolute.symm.trans_ne h₀
  have hc := terminal_current hT hσ e ha hg hi hq.toProbabilityData hq.equation
  exact ⟨q,hv,hq,⟨B,ht⟩,hc,
    hq.jointLimit_of_current hT hσ e hk hd hF hq₀ hv' ht' hc,
    fun _ hs => hq.equation_at hT hσ e hk hd hF.measurable hq₀ hv' ht' hs
      (fun i => (hc i).mono_measure (particleLaw_mono _ _ hs.2))⟩

end

end Shear

end JabinWang
