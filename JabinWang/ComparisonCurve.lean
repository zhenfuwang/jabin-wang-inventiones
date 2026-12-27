import JabinWang.ComparisonResidual
import JabinWang.RelativeSemicontinuity
import JabinWang.FisherGronwall

/-!
# The comparison curve and its interior and terminal traces
-/

namespace JabinWang

open MeasureTheory Set Filter InteractionFields
open scoped ENNReal Topology RealInnerProductSpace

namespace RoughReference

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {u w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {P Q : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s σ τ θ β K G B c M : ℝ}

/-- The entropy ceiling relative to a moving product density. The
ceiling depends only on the particles, so only the logarithmic
pairing changes when the comparison density is smoothed. -/
noncomputable def curve (q : ℝ → (Fin N → Cell d) → ℝ) (A : ℝ → ℝ)
    (r : ℝ → Cell d → ℝ) (s : ℝ) : ℝ :=
  (A s - referencePairing q r s) / N

variable {A D : ℝ → ℝ}

theorem curve_eq (hs : EntropyEndpoint (Measure.pi fun _ => torusVolume d) (q s)
    (productDensity N (r s))) (w : Fin N → ℝ × (Fin N → Cell d) → E)
    (f : Cell d → ℝ) (κ : KernelDistribution d) (τ : ℝ) :
    curve q (entropyCeiling q w f κ τ) r s =
      particleEntropy (torusVolume d) (q s) (r s) + entropyDefect q w f κ τ s / N := by
  rw [particleEntropy, normalizedRelativeEntropy_split hs, entropyDefect, ← add_div]
  unfold curve referencePairing
  ring

theorem curve_continuous (ht : 0 < t) (h : JointLimit ρ q t)
    (ha : ContinuousOn A (Icc 0 t)) (hr : TraceReference r t c) :
    ContinuousOn (curve q A r) (Icc 0 t) := by
  refine (ha.sub (show ContinuousOn (referencePairing q r) (Icc 0 t) from ?_)).div_const _
  intro s hs
  have hb := hr.log_product_bounded (N := N) hs
  exact tendsto_moving_pairing (φ := fun z => Real.log (productDensity N (r z.1) z.2))
    (ρ := q) hs le_rfl (Eventually.mono self_mem_nhdsWithin fun a hu =>
      ⟨ae_of_all _ (h.nonneg a), h.mass a hu⟩)
    hr.log_product_continuous (fun _ => hr.log_product_bounded)
    (h.continuous ht hb.measurable hb.bounded s hs)

/-- The right endpoint only needs a cluster of the joint law. The
inequality is independent of the choice of that cluster. -/
theorem curve_terminal (h : ClosedTraces ρ q (fun _ _ => 1) t D)
    (ht : 0 ≤ t) (ha : ContinuousOn A (Icc 0 t)) (hr : TraceReference r t c)
    {b : ℝ → ℝ} (hb : ContinuousOn b (Icc 0 t))
    (hle : ∀ s ∈ Ico 0 t, curve q A r s ≤ b s) : curve q A r t ≤ b t := by
  obtain ⟨U, hU, hweak⟩ := h.terminal
  have hs := right_mem_Icc.mpr ht
  have hu := hU.trans (nhdsWithin_mono t (Ico_subset_Icc_self (a := 0) (b := t)))
  have hz : ∀ᶠ a in (U : Filter ℝ), a ∈ Icc 0 t := hu self_mem_nhdsWithin
  have hf := hr.log_product_bounded (N := N) hs
  have hl : Tendsto (referencePairing q r) (U : Filter ℝ) (𝓝 (referencePairing q r t)) :=
    tendsto_moving_pairing (φ := fun z => Real.log (productDensity N (r z.1) z.2))
      (ρ := q) hs hu (hz.mono fun a hu' => ⟨ae_of_all _ (h.nonneg a), h.mass a hu'⟩)
      hr.log_product_continuous (fun _ => hr.log_product_bounded) (hweak _ hf.measurable hf.bounded)
  exact le_of_tendsto_of_tendsto (((ha t hs).tendsto.mono_left hu |>.sub hl).div_const _)
    ((hb t hs).tendsto.mono_left hu) (Eventually.mono (hU self_mem_nhdsWithin) hle)

end RoughReference

end JabinWang
