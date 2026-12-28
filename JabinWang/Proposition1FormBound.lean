import JabinWang.CriticalCompact
import JabinWang.Proposition1

/-!
# Proposition 1 and simultaneous moment estimates up to the terminal time
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {T σ σN : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {p : (Fin N → Cell d) → ℝ} {G : ℕ → Cell d → E}

open Existence

/-- A measurable representative of an initial law specified up to null sets. -/
theorem Existence.Initial.of_ae
    (hn : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (h₀ : absoluteKL (Measure.pi fun _ => torusVolume d) p ≠ ∞) :
    ∃ P : Initial N d, p =ᵐ[base N d] P.p := by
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
  exact ⟨⟨r,hr,hn',hm',hi'⟩,he⟩

omit [InnerProductSpace ℝ E] in
theorem ShiftedControl.current {ρ : ℝ → Config N d → ℝ} {δ : ℝ}
    (h : ShiftedControl p ρ T δ) (hF : StronglyMeasurable F)
    (hb : FormMultiplier (fun x => ‖F x‖)) : ParticleCurrent ρ F T := by
  obtain ⟨C,hC⟩ := hb
  have hp := add_pos_of_nonneg_of_pos hC.nonneg zero_lt_one
  intro i
  have hi := (h.estimate le_rfl hp (hC.bound (le_add_of_nonneg_right zero_le_one))
    hF.norm.measurable i).1
  exact (integrable_norm_iff (hF.comp_measurable
    ((measurable_pi_apply i).comp measurable_snd)).aestronglyMeasurable).mp hi

/-- The same selected representative provides the estimates in Proposition 1,
the full particle current and the shifted estimates for all observations. -/
theorem proposition1_of_form_bound (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hle : σ ≤ σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e)
    (hb : FormMultiplier (fun x => ‖F x‖))
    (hn : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (h₀ : absoluteKL (Measure.pi fun _ => torusVolume d) p ≠ ∞) :
    ∃ ρ w, Proposition1Solution p ρ w e F f κ σ σN T ∧ ParticleCurrent ρ F T ∧
      ShiftedControl p ρ T (currentCoefficient N κ f σN T) := by
  let m := Measure.pi fun _ : Fin N => torusVolume d
  obtain ⟨P,he⟩ := Initial.of_ae hn hm h₀
  have hσN := hσ.trans_le hle
  obtain ⟨q,w,hq,hw,hu,hx⟩ :=
    proposition1_compact_of_form_bound hT.le hσN e.orthonormal hk hd hF hb P
  have hq0 : absoluteKL m (q 0) ≠ ∞ := by rw [hq]; exact P.finite
  obtain ⟨ρ,hv,hρ,B,ht⟩ := hw.selection hN hT hσN e hk hd hF hq0
  have hinit : ρ 0 =ᵐ[m] p := by
    have hh := hv.initial.symm
    rw [hq] at hh
    exact hh.trans he.symm
  have hρ0 := hv.initial_absolute.symm.trans_ne hq0
  have hv' : ParticleVersion ρ ρ T :=
    ⟨hρ.measurable,hρ.measurable,ae_eq_refl _,ae_of_all _ fun _ => ae_eq_refl _⟩
  have htr := hv.closed ht
  have hu' := hu.congr he.symm (hv.law le_rfl)
  have hc := hu'.current hF.measurable hb
  refine ⟨ρ,w,hρ.proposition1 hN hT hσ hle e hk hd hF h₀ hinit
    (fun hs _ hst => ht.exchangeable (hx (hs.congr he)) hst) ⟨B,htr⟩
    (hρ.jointLimit_of_current hT hσN e hk hd hF hρ0 hv' htr hc) ?_,hc,hu'⟩
  exact fun _ hs => hρ.equation_at hT hσN e hk hd hF.measurable hρ0 hv' htr hs
    (fun i => (hc i).mono_measure (particleLaw_mono _ _ hs.2))

end JabinWang
