import JabinWang.JFA.ConditionalTensor
import JabinWang.JFA.EventTransfer
import JabinWang.JFA.VolumeFlow

/-!
# Transferring exponentially rare events through the entropy estimate

In a deterministic flow we may impose a terminal event by conditioning
the starting product law on its preimage. Apply the same finite-particle
comparison to this new density. The comparison must hold for general
initial laws, even when the desired conclusion concerns independent data.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter Split
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section
open Real

variable {Z : Type*} [MeasurableSpace Z] {m : Measure Z} [SigmaFinite m]
    {N : ℕ} {f q φ : Z → ℝ} {L ε b B : ℝ} {D : Shuffle (iid m N)}

/-- The finite-particle estimate required of a particular transport map. -/
def TransportBound (D : Shuffle (iid m N)) (f q : Z → ℝ) (L : ℝ) :=
  ∀ p, Density (iid m N) p → Integrable (Split.boltz p) (iid m N) →
    particleKL m p f ≠ ∞ → particleKL m (D.push p) q ≠ ∞ ∧
      (particleKL m (D.push p) q).toReal + 2 / N ≤ L * ((particleKL m p f).toReal + 2 / N)

/-- The reference probabilities are compared on an arbitrary measurable set. -/
theorem TransportBound.event (h : TransportBound D f q L)
    (hn : 0 < N) (hf : Density m f) (hq : Density m q) (hL : 0 < L)
    {s : Set (Fin N → Z)} (hs : MeasurableSet s)
    (hb : (iid (lawOfDensity m q) N).real s * exp b ≤ B) :
    iid (lawOfDensity m f) N (D.fwd ⁻¹' s) ≤ ENNReal.ofReal (exp (2 + B/L - b/L)) := by
  haveI := hf.probability
  refine measure_le_of_log_bound (hs.preimage D.mp.measurable) (hf.tensor N).measurable ?_
  intro u hu hm hsmall
  rcases eq_or_lt_of_le (zero_le (iid (lawOfDensity m f) N u)) with hz|hp
  · exact hz.symm.le.trans (zero_le _)
  obtain ⟨p,hd,hi,he,hfin,hcost⟩ := conditional_tensor hn hf hm hp hsmall
  have hs' : lawOfDensity (iid m N) (D.push p) s = 1 := by
    haveI := hd.probability
    rw [← (D.image hd).measure_preimage hs.nullMeasurableSet]
    exact le_antisymm prob_le_one (he.symm.le.trans (measure_mono hu))
  obtain ⟨hv,hh⟩ := h p hd hi hfin
  have hlow := entropy_support (D.density hd) (hq.tensor N) (finite_of_particleKL hv) hs hs'
    (b := b) (B := B) (by rw [hq.tensor_law]; exact hb)
  rw [hcost,particleKL,ENNReal.toReal_div,ENNReal.toReal_natCast] at hh
  have ha := ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.le.trans
    (ENNReal.ofReal_le_ofReal (event_cost ha hL (Nat.cast_pos.mpr hn) hh hlow))

theorem TransportBound.empirical (h : TransportBound D f q L)
    (hn : 0 < N) (hf : Density m f) (hq : Density m q) (hL : 0 < L)
    (hm : Measurable φ) (hb : ∀ z, |φ z| ≤ 1) (hε : 0 < ε) :
    iid (lawOfDensity m f) N {x | ε ≤ |empiricalGap (lawOfDensity m q) φ (D.fwd x)|} ≤
      ENNReal.ofReal (exp (2 + √2/L - N * (ε^2 / (4*L)))) := by
  haveI := hq.probability
  let s := {x : Fin N → Z | ε ≤ |empiricalGap (lawOfDensity m q) φ x|}
  have hg : BoundedObservable φ := ⟨hm,1,hb⟩
  have hs : MeasurableSet s := measurableSet_le measurable_const
    (continuous_abs.measurable.comp (hg.empirical (lawOfDensity m q)).measurable)
  obtain ⟨hi,hb'⟩ := JabinWang.proposition3 (μ := lawOfDensity m q) hn hm (ae_of_all _ hb)
  have hu := exponential_event hi hb' hs (b := N * ε^2 / 4) (fun x hx => by
    have ha := pow_le_pow_left₀ hε.le (show ε ≤ |empiricalGap (lawOfDensity m q) φ x| from hx) 2
    rw [sq_abs] at ha
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _))
      (by norm_num))
  rw [show N * (ε^2 / (4*L)) = N * ε^2 / 4 / L by ring]
  exact h.event hn hf hq hL hs hu


end
end JabinWang.JFA
