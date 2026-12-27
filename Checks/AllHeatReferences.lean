import Checks.TerminalLabels
import Checks.HeatTheorem
import JabinWang.AllReferences
import JabinWang.Proposition1Nine

/-!
# A single correction of the terminal law for a continuum of references

The input has a biased label at the assigned terminal slice. The
particle selection recovers the uniform law at every time and works
simultaneously for all positive heat diffusivities in the reference.
-/

namespace JabinWang.Checks.TerminalLabels
open MeasureTheory Set
open scoped ENNReal

variable {t : ℝ} {N : ℕ}

theorem all_heat_references (ht : 0 < t) (hn : 0 < N) :
    let m := Measure.pi (fun _ : Fin N => torusVolume 2)
    let p := flow t N
    ∃ q, ParticleVersion p q t ∧ (∀ s ∈ Icc 0 t, q s =ᵐ[m] fun _ => 1) ∧
      ∀ σ : ℝ, 0 < σ → ∃ v, EqOn v (heatProfile σ) (Icc 0 t) ∧
        ReferenceEstimates p q (heatProfile σ) v lineKernel 0 t σ 1 (1 / 2) ∧
        ∀ s ∈ Icc 0 t, 0 < particleKL (torusVolume 2) (q s) (v s) := by
  intro m p
  have hv := (version ht hn).1
  have hi : absoluteKL m (p 0) ≠ ∞ := by
    rw [← hv.initial_absolute]
    simp [absoluteKL, densityKL]
  have he := (counterexample ht).1 N hn
  have hk := lineKernel_mem
  have hd := lineKernel_solenoidal.div_mem
  have hF := (singularShear_current N).1
  obtain ⟨q, w, hq, hw, hc, ⟨B, hb⟩, hall⟩ := theorem1_all_references hn ht zero_lt_one
    (EuclideanSpace.basisFun (Fin 2) ℝ) hk hd hF hi he.1
  have heq (s) (hs : s ∈ Icc 0 t) : q s =ᵐ[m] fun _ => 1 := by
    refine hb.eq_of_limit hs measurable_const (fun _ => zero_le_one) (by simp) ?_
    exact fun φ _ => tendsto_const_nhds.congr' (hv.pairing s φ)
  refine ⟨q, hq, heq, ?_⟩
  intro σ hσ
  have hr := heat_reference hσ t
  have hf := hr.compactFlux ht hk hd shearBasis_orthonormal hF (heat_line_equation hσ t)
  obtain ⟨⟨v, hv', _, _⟩, ha⟩ := hall hσ (by norm_num : (0 : ℝ) < 1 / 2)
    (hr.regularity ht.le) (referenceExponent_mem 2) hf
  have hev := hv'.eq_of_continuous ht hr.smooth.continuous.continuousOn hv'.agree
  refine ⟨v, hev, ha v hv', ?_⟩
  intro s hs
  rw [hev hs, particleKL_congr (heq s hs) (ae_eq_refl _)]
  exact heat_strict_kl hn hσ hs.1

end JabinWang.Checks.TerminalLabels
