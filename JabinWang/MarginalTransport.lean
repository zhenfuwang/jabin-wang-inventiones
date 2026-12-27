import JabinWang.Remark5

/-!
# Transport for all ordered choices of observed labels

We use the actual laws on the torus. No representative of the density
on the faces of the cell affects these distances.
-/

namespace JabinWang
open MeasureTheory
open scoped ENNReal

variable {d k N : ℕ} {f g : (Fin N → Cell d) → ℝ} {r v : Cell d → ℝ} {p : ℝ}

theorem lawOfDensity_congr {X : Type*} [MeasurableSpace X] {m : Measure X} {a b : X → ℝ}
    (h : a =ᵐ[m] b) : lawOfDensity m a = lawOfDensity m b :=
  withDensity_congr_ae (h.mono fun _ hx => congrArg ENNReal.ofReal hx)

theorem torusLaw_congr (h : f =ᵐ[Measure.pi fun _ => torusVolume d] g) :
    torusLaw f = torusLaw g := by
  rw [torusLaw, torusLaw, lawOfDensity_congr h]

theorem torusReferenceLaw_congr (h : r =ᵐ[torusVolume d] v) :
    torusReferenceLaw r = torusReferenceLaw v := by
  rw [torusReferenceLaw, torusReferenceLaw, lawOfDensity_congr h]

noncomputable def marginalTransport (p : ℝ) (k : ℕ) (f : (Fin N → Cell d) → ℝ)
    (r : Cell d → ℝ) : ℝ≥0∞ :=
  ⨆ a : Fin k ↪ Fin N, wasserstein p ((torusLaw f).map (fun x => x ∘ a))
    (Measure.pi (fun _ : Fin k => torusReferenceLaw r))

theorem wasserstein_le_marginalTransport (a : Fin k ↪ Fin N) :
    wasserstein p ((torusLaw f).map (fun x => x ∘ a))
      (Measure.pi (fun _ : Fin k => torusReferenceLaw r)) ≤ marginalTransport p k f r :=
  le_iSup_of_le a le_rfl

theorem marginalTransport_congr (p : ℝ) (k : ℕ) (hf : f =ᵐ[Measure.pi fun _ => torusVolume d] g)
    (hr : r =ᵐ[torusVolume d] v) :
    marginalTransport p k f r = marginalTransport p k g v := by
  rw [marginalTransport, marginalTransport, torusLaw_congr hf, torusReferenceLaw_congr hr]

theorem marginalTransport_le (hp : 0 < p) (k : ℕ)
    (hf : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ f x)
    (hm : (∫ x, f x ∂Measure.pi fun _ => torusVolume d) = 1) (hMf : Measurable f)
    (hr : ∀ x, 0 ≤ r x) (hMr : Measurable r) (hn : ∫ x, r x ∂torusVolume d = 1) :
    marginalTransport p k f r ≤ transportBound p (marginalError (torusVolume d) k f r) := by
  apply iSup_le
  intro a
  rw [← torusLaw_marginal a hf hm, ← torusLaw_product k hr hMr hn]
  exact (torusLaw_transport_le hp (marginalDensity_nonneg a hf) (marginalDensity_mass a hm)
    (measurable_marginalDensity _ a hMf) hr hMr hn).trans
      (transportBound_mono hp (marginal_le_error a))

theorem ExchangeableDensity.marginalTransport_le (he : ExchangeableDensity (torusVolume d) f)
    (hp : 0 < p) (hk : 0 < k)
    (hf : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ f x)
    (hm : (∫ x, f x ∂Measure.pi fun _ => torusVolume d) = 1) (hMf : Measurable f)
    (hr : ∀ x, 0 < r x) (hMr : Measurable r) (hn : ∫ x, r x ∂torusVolume d = 1) :
    marginalTransport p k f r ≤
      1 / 2 * (k * particleKL (torusVolume d) f r / 2) ^ (1 / (2 * p)) := by
  refine iSup_le fun a => (remark5_marginal hp hk a hf hm hMf hr hMr hn).trans ?_
  have h := he.marginalKL_le hk a hf hm hMf hr hMr hn
  exact mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow
    (ENNReal.div_le_div_right (mul_le_mul_of_nonneg_left h (by positivity)) _) (by positivity))
    (by positivity)

end JabinWang
