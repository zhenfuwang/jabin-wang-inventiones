import Checks.TerminalLabels
import Checks.HeatTheorem
import JabinWang.CommonTraces

/-!
# Logarithmic balances for all heat references on a singular shear

A biased terminal label is invisible to the distributional equation.
The same selection gives an absolutely continuous log pairing and
lower semicontinuous positive relative entropy for every heat reference.
-/

namespace JabinWang.Checks.TerminalLabels
open MeasureTheory Set
open scoped ENNReal

variable {t : ℝ} {N : ℕ}

theorem common_heat_traces (ht : 0 < t) (hn : 0 < N) :
    let m := Measure.pi (fun _ : Fin N => torusVolume 2)
    let p := flow t N
    ∃ q, ParticleVersion p q t ∧ (∀ s ∈ Icc 0 t, q s =ᵐ[m] fun _ => 1) ∧
      ∀ σ : ℝ, 0 < σ →
        AbsolutelyContinuousOnInterval (referencePairing q (heatProfile σ)) 0 t ∧
        LowerSemicontinuousOn
          (fun s => particleEntropy (torusVolume 2) (q s) (heatProfile σ s)) (Icc 0 t) ∧
        ∀ s ∈ Icc 0 t, 0 < particleKL (torusVolume 2) (q s) (heatProfile σ s) := by
  intro m p
  have hv := (version ht hn).1
  have hi : absoluteKL m (p 0) ≠ ∞ := by
    rw [← hv.initial_absolute]
    simp [absoluteKL, densityKL]
  have he := (counterexample ht).1 N hn
  have hk := lineKernel_mem
  have hd := lineKernel_solenoidal.div_mem
  have hF := (singularShear_current N).1
  obtain ⟨q, w, hq, hall⟩ := theorem1_common_traces hn ht zero_lt_one
    (EuclideanSpace.basisFun (Fin 2) ℝ) hk hd hF hi he.1
  obtain ⟨B, hb⟩ := hq.traces
  have heq (s) (hs : s ∈ Icc 0 t) : q s =ᵐ[m] fun _ => 1 := by
    refine hb.eq_of_limit hs measurable_const (fun _ => zero_le_one) (by simp) ?_
    exact fun φ _ => tendsto_const_nhds.congr' (hv.pairing s φ)
  refine ⟨q, hq.version, heq, ?_⟩
  intro σ hσ
  have hr := heat_reference hσ t
  have hf := hr.compactFlux ht hk hd shearBasis_orthonormal hF (heat_line_equation hσ t)
  obtain ⟨⟨v, hv', _, _⟩, ha⟩ := hall hσ (by norm_num : (0 : ℝ) < 1 / 2)
    (hr.regularity ht.le) (referenceExponent_mem 2) hf
  have hev := hv'.eq_of_continuous ht hr.smooth.continuous.continuousOn hv'.agree
  obtain ⟨L, hl⟩ := hv'.lipschitz
  obtain ⟨C, hc⟩ := hv'.logBound
  have hself : ReferenceVersion (heatProfile σ) (heatProfile σ) t (1 / 2) := by
    refine ⟨⟨hr.smooth.continuous.continuousOn, hv'.positive,
      fun s hs => ⟨hr.lower s hs, hr.mass s hs⟩, ⟨C, ?_⟩, hr.smooth.continuous.measurable,
      fun s _ => hr.periodic s, L, ?_⟩, ae_eq_refl _, ae_of_all _ (fun _ => ae_eq_refl _)⟩
    · intro s hs
      rw [← hev hs]
      exact hc s hs
    · intro s hs
      rw [← hev hs]
      exact hl s hs
  have hvv := ha _ hself
  refine ⟨hvv.logarithm, hvv.lsc zero_lt_one, ?_⟩
  intro s hs
  rw [particleKL_congr (heq s hs) (ae_eq_refl _)]
  exact heat_strict_kl hn hσ hs.1

end JabinWang.Checks.TerminalLabels
