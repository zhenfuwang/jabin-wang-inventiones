import JabinWang.JFA.TransportEvent
import JabinWang.JFA.EmpiricalWeak

/-!
# Deviations controlled by the initial normalized entropy

The reference product probability of an initial event is exponentially
small. A change of law at time zero gives a summable remainder for any
family with summable initial normalized entropy.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter Split
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section
open Real

variable {Z : Type*} [MeasurableSpace Z] {m : Measure Z} [SigmaFinite m]
    {N : ℕ} {f q φ : Z → ℝ} {L ε b B : ℝ} {D : Shuffle (iid m N)}
variable {p : (Fin N → Z) → ℝ}

theorem initial_event (hn : 0 < N) (hp : Density (iid m N) p) (hf : Density m f)
    (hi : particleKL m p f ≠ ∞) {s : Set (Fin N → Z)} (hs : MeasurableSet s)
    {a C : ℝ} (ha : 0 < a)
    (he : iid (lawOfDensity m f) N s ≤ ENNReal.ofReal (exp (C - N * (2*a)))) :
    lawOfDensity (iid m N) p s ≤ ENNReal.ofReal (a⁻¹ + (1+exp C)/a^2) *
      ENNReal.ofReal ((particleKL m p f).toReal + 1 / (N:ℝ)^2) := by
  haveI := hf.probability
  have hn' : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  let μ := iid (lawOfDensity m f) N
  let F := s.indicator (fun _ => (N:ℝ) * (2*a))
  have hu : μ.real s * exp (N * (2*a)) ≤ exp C := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
    rw [ENNReal.toReal_ofReal (exp_pos _).le,exp_sub] at h
    exact (le_div_iff₀ (exp_pos _)).mp h
  have hv : Integrable (fun x => exp (F x)) μ ∧ (∫ x, exp (F x) ∂μ) ≤ 1 + exp C := by
    obtain ⟨hj,hb⟩ := exp_indicator (m := μ) hs (N * (2*a))
    exact ⟨hj,hb.trans (add_le_add le_rfl hu)⟩
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine (event_entropy hp (hf.tensor N) (finite_of_particleKL hi) hs
    (mul_pos hn' ha) (F := F) (B := 1 + exp C) ?_
    (by rw [hf.tensor_law]; exact hv.1) (by rw [hf.tensor_law]; exact hv.2)).trans ?_
  · intro x hx
    rw [show F x = _ from indicator_of_mem hx _]
    exact le_of_eq (by ring)
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (event_polynomial hn' ha
    ENNReal.toReal_nonneg (by positivity)))
  rw [particleKL,ENNReal.toReal_div,ENNReal.toReal_natCast]
  unfold iid
  exact le_of_eq (by field_simp)

theorem TransportBound.tail (h : TransportBound D f q L)
    (hn : 0 < N) (hf : Density m f) (hq : Density m q) (hL : 0 < L)
    (hp : Density (iid m N) p) (hi : particleKL m p f ≠ ∞)
    (hm : Measurable φ) (hb : ∀ z, |φ z| ≤ 1) (hε : 0 < ε) :
    let a := ε^2 / (8*L)
    lawOfDensity (iid m N) p {x | ε ≤ |empiricalGap (lawOfDensity m q) φ (D.fwd x)|} ≤
      ENNReal.ofReal (a⁻¹ + (1+exp (2+√2/L))/a^2) *
        ENNReal.ofReal ((particleKL m p f).toReal + 1 / (N:ℝ)^2) := by
  intro a
  have hg : BoundedObservable φ := ⟨hm,1,hb⟩
  have hs : MeasurableSet {x | ε ≤ |empiricalGap (lawOfDensity m q) φ (D.fwd x)|} :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp ((hg.empirical (lawOfDensity m q)).measurable.comp
        D.mp.measurable))
  refine initial_event hn hp hf hi hs (by unfold a; positivity) ?_
  rw [show 2*a = ε^2 / (4*L) by unfold a; ring]
  exact h.empirical hn hf hq hL hm hb hε


end
end JabinWang.JFA
