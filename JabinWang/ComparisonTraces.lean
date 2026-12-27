import JabinWang.RelativeSemicontinuity

/-!
# Two real-valued entropy bounds on one selection

The upper bounds for the extended divergences convert back to the
integrals in the paper. This step uses finite initial entropy and the
integrability of the logarithmic ratios on the selected flow.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {ρ q : ℝ → (Fin N → Cell d) → ℝ}
  {r v : ℝ → Cell d → ℝ} {B : ℝ → ℝ} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {t σ σN c : ℝ}

namespace ReferenceEstimates

variable (h : ReferenceEstimates ρ q r v κ f t σ σN c)
  (hN : 0 < N) (ht : 0 ≤ t) (hρ : ProbabilityData ρ t)
  (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
  (hv : ReferenceVersion r v t c) (hq : ClosedTraces ρ q (fun _ _ => 1) t B)
  (hc : ContinuousOn (referencePairing q v) (Icc 0 t))
include h hN ht hρ h0 hv hq hc

theorem original_traces (hσ : 0 < σ) (hle : σ ≤ σN) :
    ClosedTraces ρ q v t (FirstOrder.upper ρ r κ f t σ σN c) := by
  refine hq.change_reference hv.toTraceReference hc fun s hs => ?_
  have hb := (h.original hle).2 s hs
  rw [FirstOrder.extendedUpper_eq hN ht hσ hs.1 hv hρ h0] at hb
  have hpos : 0 ≤ FirstOrder.upper ρ r κ f t σ σN c s := by
    have hh := ENNReal.toReal_nonneg.trans_eq (hv.initial_kl ht hN hρ).2
    have hm : 0 ≤ FirstOrder.coefficient ρ r f t σ σN c := FirstOrder.coefficient_nonneg hσ hρ
    have := hs.1
    unfold FirstOrder.upper entropyUpperBound
    positivity
  have he := particleKL_formula hN (ae_of_all _ (hq.nonneg s)) (hq.mass s hs)
    (ae_of_all _ (hv.pos hs)) (hv.density s hs).2
  exact he.2.symm.trans_le ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
    (ENNReal.toReal_ofReal hpos))

theorem quadratic_traces {θ : ℝ} (hθ : 0 < θ) (hle : θ ≤ σN) :
    ClosedTraces ρ q v t (FirstOrder.quadraticUpper ρ r κ t θ σ σN c) := by
  refine hq.change_reference hv.toTraceReference hc fun s hs => ?_
  obtain ⟨hi, he⟩ := hv.initial_kl ht hN hρ
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hb : 0 ≤ viscosityRate σ σN (d * (FirstOrder.size r t / c)) :=
    viscosityRate_nonneg _ _ (hθ.trans_le hle)
  have hinit := ENNReal.toReal_nonneg.trans_eq he
  have htime := mul_nonneg hb hs.1
  have hz := particleKL_formula hN (ae_of_all _ (hq.nonneg s)) (hq.mass s hs)
    (ae_of_all _ (hv.pos hs)) (hv.density s hs).2
  have hl := ENNReal.toReal_nonneg.trans_eq hz.2
  have hfin := hz.1.mpr (hq.reference_endpoint hv.toTraceReference hs).integrable_log_ratio
  dsimp only [FirstOrder.quadraticUpper, shiftedUpper]
  apply le_sub_iff_add_le.mpr
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le
    (add_nonneg (add_nonneg hinit (by positivity)) htime))).mp
  rw [ENNReal.ofReal_add hl (by positivity), ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_add (by positivity) htime, ENNReal.ofReal_add hinit (by positivity),
    ← hz.2, ← he, ENNReal.ofReal_toReal (hi.mpr h0), ENNReal.ofReal_toReal hfin,
    ENNReal.ofReal_div_of_pos hn, ENNReal.ofReal_one, ENNReal.ofReal_natCast]
  exact h.quadratic θ hθ hle s hs

end ReferenceEstimates
end JabinWang
