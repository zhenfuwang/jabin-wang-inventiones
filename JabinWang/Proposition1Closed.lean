import JabinWang.Proposition1Symmetry
import JabinWang.Proposition1Nine
import JabinWang.TraceSymmetry
import JabinWang.PowerCurrent

/-!
# Closed entropy solutions from an initial probability law
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {T σ σN : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {p : (Fin N → Cell d) → ℝ}

theorem ExchangeableDensity.congr {r : (Fin N → Cell d) → ℝ}
    (h : ExchangeableDensity (torusVolume d) p)
    (he : p =ᵐ[Measure.pi fun _ => torusVolume d] r) :
    ExchangeableDensity (torusVolume d) r := by
  intro a
  have hp := (measurePreserving_piCongrLeft (fun _ : Fin N => torusVolume d) a).symm
  filter_upwards [hp.quasiMeasurePreserving.ae he, h a, he] with x hx ha he'
  exact hx.symm.trans (ha.trans he')

/-- Selecting a representative supplies (8) and the exchangeability
identity at every time, including the terminal time. The initial
density is prescribed as an almost everywhere class. -/
theorem proposition1_closed (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hle : σ ≤ σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (hb : MemLp F ∞ (torusVolume d))
    (hn : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (h₀ : absoluteKL (Measure.pi fun _ => torusVolume d) p ≠ ∞) :
    ∃ ρ w, ClosedEntropySolution ρ w e F f κ σN T ∧
      ρ 0 =ᵐ[Measure.pi fun _ => torusVolume d] p ∧
      (ExchangeableDensity (torusVolume d) p →
        ∀ s ∈ Icc 0 T, ExchangeableDensity (torusVolume d) (ρ s)) ∧
      (∃ B, ClosedTraces ρ ρ (fun _ _ => 1) T (fun _ => B)) ∧ JointLimit ρ ρ T ∧
      ∀ s ∈ Icc 0 T, ParticleEquationAt ρ ρ e F κ σN s := by
  let m := Measure.pi fun _ : Fin N => torusVolume d
  have hi : Integrable p m := by
    by_contra hu
    exact (hm.trans_ne one_ne_zero) (integral_undef hu)
  let r := hi.1.mk p
  have he : p =ᵐ[m] r := hi.1.ae_eq_mk
  have hr : Measurable r := hi.1.stronglyMeasurable_mk.measurable
  have hn' : ∀ᵐ x ∂m, 0 ≤ r x := by
    filter_upwards [hn,he] with x hx he' using hx.trans_eq he'
  have hm' : (∫ x, r x ∂m) = 1 := (integral_congr_ae he).symm.trans hm
  have hi' : absoluteKL m r ≠ ∞ :=
    (densityKL_congr he.symm (ae_eq_refl _)).trans_ne h₀
  obtain ⟨q,hq,⟨w,hw⟩,hx⟩ :=
    proposition1_choice hT.le (hσ.trans_le hle) e.orthonormal hk hd hF hb hr hn' hm' hi'
  obtain ⟨ρ,hv,hρ,B,ht⟩ := hw.selection hN hT (hσ.trans_le hle) e hk hd hF (by
    rw [hq]
    exact hi')
  have hinit : ρ 0 =ᵐ[m] p := by
    have ha := hv.initial.symm
    rw [hq] at ha
    exact ha.trans he.symm
  have hv' : ParticleVersion ρ ρ T :=
    ⟨hρ.measurable,hρ.measurable,ae_eq_refl _,ae_of_all _ fun _ => ae_eq_refl _⟩
  have htr := hv.closed ht
  have hρ0 : absoluteKL m (ρ 0) ≠ ∞ := (densityKL_congr hinit (ae_eq_refl _)).trans_ne h₀
  have hσN := hσ.trans_le hle
  have htest := hρ.testing hσN e.orthonormal hρ0 hρ.nonneg hρ.mass
  have hfi := (hρ.finiteAt hρ0 T (right_mem_Icc.mpr hT.le)).fisher
  have hcur := htest.current_of_memLp hT.le e.orthonormal hfi hF.measurable hF.periodic
    (hb.mono_exponent le_top)
  exact ⟨ρ,w,hρ,hinit,fun hs _ hst => ht.exchangeable (hx (hs.congr he)) hst,⟨B,htr⟩,
    hρ.jointLimit_of_current hT hσN e hk hd hF hρ0 hv' htr hcur,
    fun _ hs => hρ.equation_at hT hσN e hk hd hF.measurable hρ0 hv' htr hs
      (fun i => (hcur i).mono_measure (particleLaw_mono _ _ hs.2))⟩

end JabinWang
