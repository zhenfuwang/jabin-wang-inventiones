import JabinWang.VersionEquation

/-!
# Transferring Theorem 1 between density versions

The initial entropy, the upper bound, all the weak traces, and the
almost-everywhere estimate are unchanged by the choice of density.
In particular the selected representative satisfies the particle
equation and entropy inequality with the same weak gradient.
-/

namespace JabinWang
open MeasureTheory Set Filter

variable {N d : ℕ} {ρ q p : ℝ → (Fin N → Cell d) → ℝ} {v r : ℝ → Cell d → ℝ}
  {B : ℝ → ℝ} {f : Cell d → ℝ} {κ : KernelDistribution d} {σ σN t u c : ℝ}

namespace ParticleVersion

theorem restrict (h : ParticleVersion ρ q t) (hu : u ≤ t) : ParticleVersion ρ q u :=
  ⟨h.measurable, h.measurable', h.initial,
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hu) h.agree⟩

theorem jointLimit (h : ParticleVersion ρ q t) (hj : JointLimit ρ p t) :
    JointLimit q p t :=
  ⟨hj.measurable, hj.nonneg, hj.mass,
    fun s hs φ hm hb => (hj.limit s hs φ hm hb).congr' (h.pairing s φ)⟩

theorem closed (h : ParticleVersion ρ q t) (hc : ClosedTraces ρ p v t B) :
    ClosedTraces q p v t B := by
  have hi : InteriorJoint q p t :=
    ⟨fun u hu => (h.restrict hu.2.le).jointLimit (hc.localLimit u hu),
      hc.initial.trans h.initial, (hc.agree.and h.agree).mono fun _ hs => hs.1.trans hs.2⟩
  exact ⟨hi, hc.measurable, hc.nonneg, hc.mass, hc.terminal, hc.lsc, hc.estimate⟩

theorem aeBound (h : ParticleVersion ρ q t) (ha : AEEntropyBound ρ v t B) :
    AEEntropyBound q v t B := by
  filter_upwards [ha, h.agree, h.entropy] with s hs he hh
  obtain ⟨hp, hm, hi, hb⟩ := hs
  refine ⟨?_, (integral_congr_ae he.symm).trans hm, hi.congr ?_, (hh _).symm.trans_le hb⟩
  · filter_upwards [he, hp] with x hx hx'
    rwa [← hx]
  · filter_upwards [he] with x hx
    rw [hx]

theorem estimate (h : ParticleVersion ρ q t) (ha : FirstOrder.LocalEstimate ρ r κ f t σ σN c) :
    FirstOrder.LocalEstimate q r κ f t σ σN c := by
  refine ⟨?_, ?_⟩
  · filter_upwards [ha.ae, h.entropy] with s hs hh
    rwa [← hh, ← h.upper]
  · obtain ⟨v, p, hv, hi, he, hb, hc⟩ := ha.traces
    rw [← h.upper]
    exact ⟨v, p, hv, hi, he, h.aeBound hb, h.closed hc⟩

end ParticleVersion

theorem ClosedTraces.version (h : ClosedTraces ρ q v t B)
    (hm : Measurable (Function.uncurry ρ)) : ParticleVersion ρ q t :=
  ⟨hm, h.measurable, h.initial.symm, h.agree.mono fun _ hs => hs.symm⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E} {F : Cell d → E}

theorem ClosedTraces.solution (h : ClosedTraces ρ q v t B) (ht : 0 ≤ t)
    (hsol : InteriorEntropySolution ρ w e F f κ σN t) :
    InteriorEntropySolution q w e F f κ σN t :=
  hsol.congr ht (h.version hsol.measurable) h.nonneg h.mass

end JabinWang
