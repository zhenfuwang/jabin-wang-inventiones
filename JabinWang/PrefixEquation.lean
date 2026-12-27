import JabinWang.PrefixRate
import JabinWang.Proposition1Nine

/-!
# Equation (6) with a terminal pairing

The initial law and the space-time integrals are those of the input
solution. Only the endpoint pairing needs the chosen trace. No time
cutoff or vanishing condition is imposed on the test.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Testing (6) on the interval from zero to s. -/
def ParticleEquationAt (ρ q : ℝ → (Fin N → Cell d) → ℝ)
    (e : Fin d → E) (F : Cell d → E) (κ : KernelDistribution d) (σN s : ℝ) : Prop :=
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  let μ := particleLaw m ρ s
  ∀ φ, MovingConfiguration φ →
    PairLimits μ κ e (movingTest e φ) ∧ Integrable (regularParticleTest e F σN φ) μ ∧
    (∫ z, regularParticleTest e F σN φ z ∂μ) + particleInteraction μ κ e φ +
      (∫ x, ρ 0 x * φ (0, x) ∂m) = ∫ x, q s x * φ (s, x) ∂m

variable {ρ q : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {v : ℝ → Cell d → ℝ} {B : ℝ → ℝ} {F : Cell d → E} {f : Cell d → ℝ}
  {κ : KernelDistribution d} {t s σN : ℝ}

theorem ClosedEntropySolution.interior
    (ht : 0 < t) (hσ : 0 < σN) (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : StronglyMeasurable F)
    (h : ClosedEntropySolution q w e F f κ σN t)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (q 0) ≠ ∞) :
    InteriorEntropySolution q w e F f κ σN t := by
  have hv : ParticleVersion q q t :=
    ⟨h.measurable, h.measurable, ae_eq_refl _, ae_of_all _ fun _ => ae_eq_refl _⟩
  exact (h.finite ht hσ e hk hd hF h0).normalized ht.le e.orthonormal hv h.nonneg h.mass

theorem ClosedEntropySolution.equation_at (ht : 0 < t) (hσ : 0 < σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : StronglyMeasurable F)
    (h : ClosedEntropySolution q w e F f κ σN t)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (hv : ParticleVersion ρ q t) (htr : ClosedTraces ρ q v t B)
    (hs : s ∈ Icc 0 t) (hi : ParticleCurrent ρ F s) :
    ParticleEquationAt ρ q e F κ σN s := by
  have hq0 := hv.initial_absolute.symm.trans_ne h0
  have hb := h.interior ht hσ e hk hd hF hq0
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  intro φ hφ
  have hf := (h.finiteAt hq0 s hs).fisher
  obtain ⟨hp, _, hreg, hrate, hr⟩ := hb.testing.rate_at (σN := σN) hs hf e.orthonormal
    (kernelSplit_chosen hk hd) ((hv.current_iff hs.2).mp hi) hφ
  have he := (hv.closed htr).moving_balance hs hφ hrate (hb.equation φ hφ)
  have he0 : (∫ x, ρ 0 x * φ (0, x) ∂m) = ∫ x, q 0 x * φ (0, x) ∂m :=
    integral_congr_ae (hv.initial.mul (ae_eq_refl _))
  erw [hv.law hs.2, he0]
  refine ⟨hp, hreg, ?_⟩
  rw [hr, ← he, sub_add_cancel]

/-- Every earlier time is an admissible endpoint under Definition 2 alone. -/
theorem ClosedEntropySolution.equation_before (ht : 0 < t) (hσ : 0 < σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : StronglyMeasurable F)
    (h : ClosedEntropySolution q w e F f κ σN t)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (hv : ParticleVersion ρ q t) (htr : ClosedTraces ρ q v t B) (hs : s ∈ Ico 0 t) :
    ParticleEquationAt ρ q e F κ σN s := by
  have hn := norm_le_sum_abs_inner_of_expansion e.orthonormal (fun v => by
    simpa only [real_inner_comm v] using (e.sum_repr' v).symm)
  have hb := h.testing hσ e.orthonormal (hv.initial_absolute.symm.trans_ne h0) h.nonneg h.mass
  exact h.equation_at ht hσ e hk hd hF h0 hv htr ⟨hs.1, hs.2.le⟩
    ((hv.current_iff hs.2.le).mpr (hb.current_before e.orthonormal hn hF hs))

end JabinWang
