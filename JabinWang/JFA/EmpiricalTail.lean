import JabinWang.JFA.Empirical
import JabinWang.JFA.VacuumDual

/-!
# Summable error for rare empirical deviations

Testing the entropy with a multiple of an event indicator retains an
exponentially small reference term. Its summable polynomial relaxation
will suffice for almost sure convergence under summable entropy.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter Real
open scoped ENNReal Topology
noncomputable section

variable {Z : Type*} [MeasurableSpace Z] {m : Measure Z}

/-- A relative entropy bound for an event on which F is large.
The reference exponential integral is the only moment required. -/
theorem event_entropy {p q F : Z → ℝ} {s : Set Z} {r B : ℝ}
    (hp : Density m p) (hq : Density m q) (hf : densityKL m p q ≠ ∞)
    (hs : MeasurableSet s) (hr : 0 < r) (h : ∀ z ∈ s, 2 * r ≤ F z)
    (hi : Integrable (fun z => exp (F z)) (lawOfDensity m q))
    (hb : (∫ z, exp (F z) ∂lawOfDensity m q) ≤ B) :
    lawOfDensity m p s ≤ ENNReal.ofReal (((densityKL m p q).toReal + B / exp r) / r) := by
  haveI := hp.probability
  haveI := hq.probability
  let g := s.indicator (fun _ => r)
  have hg : BoundedObservable g := by
    refine ⟨measurable_const.indicator hs,r,fun z => ?_⟩
    by_cases hz : z ∈ s <;> simp [g,hz,abs_of_pos hr,hr.le]
  have hv := test_of_kl hp hq hf hg.measurable hg.bounded
  rw [entropyTest,← hp.integral,← hq.integral] at hv
  have he : (∫ z, exp (g z) ∂lawOfDensity m q) ≤ 1 + B / exp r := by
    have he' : ∀ z, exp (g z) ≤ 1 + exp (F z) / exp r := by
      intro z
      by_cases hz : z ∈ s
      · rw [show g z = r from indicator_of_mem hz _,← exp_sub]
        exact (exp_le_exp.mpr (by linarith [h z hz] : r ≤ F z - r)).trans
          (le_add_of_nonneg_left zero_le_one)
      · rw [show g z = 0 from indicator_of_notMem hz _,exp_zero]
        exact le_add_of_nonneg_right (by positivity)
    refine (integral_mono (hg.exponential.integrable _)
      ((integrable_const (1 : ℝ)).add (hi.div_const (exp r))) he').trans ?_
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) (hi.div_const _),integral_div]
    simpa using add_le_add (le_refl (1 : ℝ)) (div_le_div_of_nonneg_right hb (exp_pos r).le)
  refine (Integrable.measure_le_integral ((hg.integrable (lawOfDensity m p)).div_const r)
    (ae_of_all _ fun z => div_nonneg (indicator_nonneg (s := s) (f := fun _ => r)
      (fun _ _ => hr.le) z) hr.le) (s := s) ?_).trans ?_
  · intro z hz
    simp [g,hz,hr.ne']
  · rw [integral_div]
    apply ENNReal.ofReal_le_ofReal
    exact div_le_div_of_nonneg_right (by linarith) hr.le

variable [SigmaFinite m] {N : ℕ} {p : (Fin N → Z) → ℝ} {q φ : Z → ℝ}

theorem empirical_tail (hn : 0 < N) (hp : Density (iid m N) p) (hq : Density m q)
    (hf : particleKL m p q ≠ ∞) (hφ : Measurable φ) (hb : ∀ z, |φ z| ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    let a := ε ^ 2 / 8
    lawOfDensity (iid m N) p {x | ε ≤ |empiricalGap (lawOfDensity m q) φ x|} ≤
      ENNReal.ofReal (((particleKL m p q).toReal + √2 / (N * exp (N * a))) / a) := by
  intro a
  haveI := hq.probability
  have hn' : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
  have ha : 0 < a := by unfold a; positivity
  have hm : BoundedObservable φ := ⟨hφ,1,hb⟩
  have hs : MeasurableSet {x : Fin N → Z | ε ≤ |empiricalGap (lawOfDensity m q) φ x|} :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp (hm.empirical (lawOfDensity m q)).measurable)
  let F (x : Fin N → Z) := N * empiricalGap (lawOfDensity m q) φ x ^ 2 / 4
  have hh {x : Fin N → Z} (hx : ε ≤ |empiricalGap (lawOfDensity m q) φ x|) :
      2 * (N * a) ≤ F x := by
    have h2 := pow_le_pow_left₀ hε.le hx 2
    rw [sq_abs] at h2
    unfold F a
    linarith [mul_le_mul_of_nonneg_left h2 hn'.le]
  have he := JabinWang.proposition3 (μ := lawOfDensity m q) hn hφ (ae_of_all _ hb)
  refine (event_entropy hp (hq.tensor N) (finite_of_particleKL hf) hs
    (mul_pos hn' ha) (F := F) (fun _ hx => hh hx)
    (by rw [hq.tensor_law]; exact he.1) (B := √2) (by rw [hq.tensor_law]; exact he.2)).trans_eq ?_
  rw [particleKL, ENNReal.toReal_div, ENNReal.toReal_natCast]
  congr 1
  unfold iid
  field_simp

end
end JabinWang.JFA
