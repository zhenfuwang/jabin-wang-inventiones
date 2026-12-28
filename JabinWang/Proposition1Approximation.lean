import JabinWang.ExistenceFormEquation
import JabinWang.FieldFormNorm
import JabinWang.Proposition1
import JabinWang.Theorem1Form

/-!
# Proposition 1 from divergence preserving approximation
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {T σ σN : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {p : (Fin N → Cell d) → ℝ} {G : ℕ → Cell d → E}

/-- Construct the compact equation with the original measurable initial
density and the symmetry of that density. -/
theorem proposition1_choice_of_approximation (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (ha : FieldApproximation F f e G)
    (hp : Measurable p)
    (hn : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (h₀ : absoluteKL (Measure.pi fun _ => torusVolume d) p ≠ ∞) :
    ∃ (ρ : ℝ → (Fin N → Cell d) → ℝ) (w : Fin N → ℝ × (Fin N → Cell d) → E),
      ρ 0 = p ∧ CompactEntropySolution ρ w e F f κ σN T ∧
      (ExchangeableDensity (torusVolume d) p → ExchangeableOn ρ T) := by
  obtain ⟨W,Y,hs⟩ := kernel_decomposition hk hd
  let A : Existence.FormSystems e F f κ σN := ⟨hσ,hF,G,ha,W,Y,hs⟩
  exact A.entropy ⟨p,hp,hn,hm,h₀⟩ hN hT hk hd

/-- The selected solution has integrable current through time T, preserves
exchangeability, and satisfies (8), (9) and (10) on the closed interval. -/
theorem proposition1_of_approximation (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hle : σ ≤ σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (ha : FieldApproximation F f e G)
    (hn : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (h₀ : absoluteKL (Measure.pi fun _ => torusVolume d) p ≠ ∞) :
    ∃ ρ w, Proposition1Solution p ρ w e F f κ σ σN T ∧ ParticleCurrent ρ F T := by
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
  have hσN := hσ.trans_le hle
  obtain ⟨q,w,hq,hw,hx⟩ :=
    proposition1_choice_of_approximation hN hT hσN e hk hd hF ha hr hn' hm' hi'
  have hq0 : absoluteKL m (q 0) ≠ ∞ := by rw [hq]; exact hi'
  obtain ⟨ρ,hv,hρ,B,ht⟩ := hw.selection hN hT hσN e hk hd hF hq0
  have hinit : ρ 0 =ᵐ[m] p := by
    have hh := hv.initial.symm
    rw [hq] at hh
    exact hh.trans he.symm
  have hρ0 := hv.initial_absolute.symm.trans_ne hq0
  have hv' : ParticleVersion ρ ρ T :=
    ⟨hρ.measurable,hρ.measurable,ae_eq_refl _,ae_of_all _ fun _ => ae_eq_refl _⟩
  have htr := hv.closed ht
  have hb := ((ha.approximable hF).norm e hF).multiplier
  have hc := hρ.form_current e hT.le hρ0 hF hb
  refine ⟨ρ,w,hρ.proposition1 hN hT hσ hle e hk hd hF h₀ hinit
    (fun hs _ hst => ht.exchangeable (hx (hs.congr he)) hst) ⟨B,htr⟩
    (hρ.jointLimit_of_current hT hσN e hk hd hF hρ0 hv' htr hc) ?_,hc⟩
  exact fun _ hs => hρ.equation_at hT hσN e hk hd hF.measurable hρ0 hv' htr hs
    (fun i => (hc i).mono_measure (particleLaw_mono _ _ hs.2))

end JabinWang
