import JabinWang.CurrentEquation
import JabinWang.ParticleSelection

/-!
# The essential limit at the final time for a finite external current

The scalar balance holds for tests reaching the final time. The
resulting weak time trace determines every essential cluster, even
one selected using a different comparison density.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q p : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {v : ℝ → Cell d → ℝ} {B : ℝ → ℝ} {F : Cell d → E} {f : Cell d → ℝ}
  {κ : KernelDistribution d} {t s σN : ℝ}

theorem ClosedTraces.of_jointLimit (h : ClosedTraces ρ q v t B) (hj : JointLimit ρ p t) :
    JointLimit ρ q t :=
  hj.congr h.measurable h.nonneg fun s hs =>
    h.eq_of_limit hs hj.measurable.of_uncurry_left (hj.nonneg s) (hj.mass s hs)
      (fun φ hφ => hj.limit s hs φ hφ.1.continuous.measurable hφ.2.2)

theorem InteriorEntropySolution.spaceTime_of_current (ht : 0 < t) (hσ : 0 < σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h : InteriorEntropySolution q w e F f κ σN t) (hi : ParticleCurrent q F t) :
    SpaceTimeParticleEquation q e F κ σN t := by
  have hs := kernelSplit_chosen hk hd
  have hf := h.fisher_closed ht hσ e.orthonormal hs
    (mul_nonneg (by norm_num) (kernelNorm_nonneg κ)) hF
  intro φ hφ hp p b g
  have htest : MovingConfiguration φ := ⟨hφ, hp⟩
  obtain ⟨_, hb, _, hg, _⟩ := h.testing.rate_at (σN := σN) (right_mem_Icc.mpr ht.le) hf
    e.orthonormal hs hi htest
  haveI := particleLaw_finite h.measurable h.nonneg h.mass
  have ha := (particleLaw_integral (m := Measure.pi (fun _ : Fin N => torusVolume d))
    ht.le h.measurable h.nonneg (continuous_particle_integrable hφ.continuous)).2
  exact ⟨hb, fun _ hη hend => (h.equation φ htest).extend ht.le le_rfl ha hg hη hend⟩

/-- Every selected flow has the same terminal law and is continuous
against all bounded measurable functions on the whole interval. -/
theorem ClosedEntropySolution.jointLimit_of_current (ht : 0 < t) (hσ : 0 < σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h : ClosedEntropySolution q w e F f κ σN t)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (hv : ParticleVersion ρ q t) (htr : ClosedTraces ρ q v t B) (hi : ParticleCurrent ρ F t) :
    JointLimit ρ q t := by
  have hiq := (hv.current_iff le_rfl).mp hi
  have ha := h.interior ht hσ e hk hd hF.measurable (hv.initial_absolute.symm.trans_ne h0)
  have he := ha.spaceTime_of_current ht hσ e hk hd hF hiq
  have hb := he.joint.balance ht h.measurable h.nonneg h.mass
  obtain ⟨p, hp, _⟩ := hb.jointLimit ht h.measurable h.nonneg h.mass
    (ha.uniform_absolute hσ e.orthonormal hk hd hF)
  exact htr.of_jointLimit (hv.symm.jointLimit hp)

end JabinWang
