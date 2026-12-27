import JabinWang.ClosedLogBalance

/-!
# Changing the reference in a lower semicontinuous entropy curve

For a selection made with the uniform density, the relative entropy
differs from the absolute entropy by an absolutely continuous term.
At each time the logarithmic pairing has the same value on every
essential cluster, even without uniqueness of the terminal law.
-/

namespace JabinWang
open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {N d : ℕ} {ρ q : ℝ → (Fin N → Cell d) → ℝ}
  {p : (Fin N → Cell d) → ℝ} {v : ℝ → Cell d → ℝ}
  {B : ℝ → ℝ} {t s c : ℝ}

theorem EssentialCluster.referencePairing_eq (h : EssentialCluster ρ p t s)
    (hs : s ∈ Icc 0 t) (hv : TraceReference v t c) (hq : ParticleVersion ρ q t)
    (hp : ∀ u x, 0 ≤ q u x)
    (hm : ∀ u ∈ Icc 0 t, (∫ x, q u x ∂Measure.pi fun _ => torusVolume d) = 1)
    (hc : ContinuousOn (referencePairing q v) (Icc 0 t)) :
    logPairing (Measure.pi fun _ => torusVolume d) p (productDensity N (v s)) =
      referencePairing q v s := by
  obtain ⟨l, hl, hle, hlim⟩ := h
  have he := hle.trans (traceFilter_le t s)
  have ha : ∀ᶠ u in l, u ∈ Icc 0 t := he self_mem_nhdsWithin
  refine tendsto_nhds_unique (f := referencePairing q v) ?_ ((hc s hs).tendsto.mono_left he)
  have hb := hv.log_product_bounded (N := N) hs
  refine tendsto_moving_pairing (φ := fun z => Real.log (productDensity N (v z.1) z.2))
    (ρ := q) hs he (ha.mono fun u hu => ⟨ae_of_all _ (hp u), hm u hu⟩)
    hv.log_product_continuous (fun _ => hv.log_product_bounded) ?_
  exact (hlim _ hb.measurable hb.bounded).congr' ((hq.pairing s _).filter_mono hle)

namespace ClosedTraces

variable (h : ClosedTraces ρ q (fun _ _ => 1) t B)
  (hv : TraceReference v t c)
include h hv

theorem reference_endpoint (hs : s ∈ Icc 0 t) :
    EntropyEndpoint (Measure.pi fun _ => torusVolume d) (q s) (productDensity N (v s)) := by
  refine ⟨ae_of_all _ (h.nonneg s), ae_of_all _ fun x => (hv.prod_pos hs x).le,
    ae_of_all _ fun x hx => ((hv.prod_pos hs x).ne' hx).elim, ?_,
    (hv.log_product_bounded hs).weighted (integrable_of_integral_eq_one (h.mass s hs))⟩
  simpa [productDensity] using (h.estimate s hs).integrable

theorem entropy_split (hs : s ∈ Icc 0 t) :
    particleEntropy (torusVolume d) (q s) (v s) =
      particleEntropy (torusVolume d) (q s) (fun _ => 1) + -(referencePairing q v s / N) := by
  unfold particleEntropy
  rw [normalizedRelativeEntropy_split (h.reference_endpoint hv hs)]
  simp [normalizedRelativeEntropy, productDensity, referencePairing, logPairing, sub_eq_add_neg, add_div, neg_div]

theorem relative_lsc (hc : ContinuousOn (referencePairing q v) (Icc 0 t)) :
    LowerSemicontinuousOn (fun s => particleEntropy (torusVolume d) (q s) (v s)) (Icc 0 t) := by
  have ha := h.lsc.add (hc.div_const (N : ℝ)).neg.lowerSemicontinuousOn
  intro s hs b hlt
  dsimp only at hlt ⊢
  rw [h.entropy_split hv hs] at hlt
  filter_upwards [ha s hs b hlt, self_mem_nhdsWithin] with u hu hut
  simpa only [h.entropy_split hv hut] using hu

theorem change_reference {G : ℝ → ℝ} (hc : ContinuousOn (referencePairing q v) (Icc 0 t))
    (hb : ∀ s ∈ Icc 0 t, particleEntropy (torusVolume d) (q s) (v s) ≤ G s) :
    ClosedTraces ρ q v t G :=
  ⟨h.toInteriorJoint, h.measurable, h.nonneg, h.mass, h.terminal, h.relative_lsc hv hc,
    fun s hs => ⟨(h.reference_endpoint hv hs).integrable_log_ratio, hb s hs⟩⟩

end ClosedTraces
end JabinWang
