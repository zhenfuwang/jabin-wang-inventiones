import JabinWang.InviscidClosedEnergy
import JabinWang.InviscidSelected
import JabinWang.TraceComparison

/-!
# One particle representative for all comparisons in Theorem 2

The selected particle flow satisfies the original weak equation.
For each continuous reference, every continuous upper bound for
relative entropy transfers to all selected laws, with a fixed shift
allowed on the left. Essential suprema become ordinary suprema.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {e : Fin d → E} {F : Cell d → E}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {f D : Cell d → ℝ}
  {K : Fin d → Cell d → ℝ} {τ t A L c B C : ℝ}
  {r v : ℝ → Cell d → ℝ} {p : ℝ × Cell d → ℝ}

theorem SelectedDensity.reference (h : SelectedDensity r p t c B C) (hc : 0 < c) :
    ReferenceVersion r (Function.curry p) t c := by
  refine ⟨⟨h.continuous.continuousOn, hc, fun s _ => ⟨fun x => h.lower (s,x), h.mass s⟩,
    ⟨max (-Real.log c) (Real.log B), ?_⟩, h.continuous.measurable,
    fun s _ => h.periodic s, C, fun s _ => h.spatial s⟩, h.initial, h.agree⟩
  intro s _ x
  have hlo := h.lower (s,x)
  have hhi := (Real.le_norm_self _).trans (h.bounded (s,x))
  rw [Real.norm_eq_abs, abs_le, neg_le]
  exact ⟨(neg_le_neg (Real.log_le_log hc hlo)).trans (le_max_left _ _),
    (Real.log_le_log (hc.trans_le hlo) hhi).trans (le_max_right _ _)⟩

structure ClosedFlow (ρ q : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (F : Cell d → E) (f : Cell d → ℝ) (K : Fin d → Cell d → ℝ)
    (D : Cell d → ℝ) (A L τ t : ℝ) : Prop where
  version : ParticleVersion ρ q t
  solution : ClosedSolution q w e F f K D A L τ t
  traces : ∃ B, ClosedTraces ρ q (fun _ _ => 1) t (fun _ => B)

theorem WeakSolution.selection (h : WeakSolution ρ w e F f K D A τ t)
    (hN : 0 < N) (hd : 0 < d) (ht : 0 < t) (hτ : 0 ≤ τ)
    (he : Orthonormal ℝ e) (hF : BoundedDivergence F f e)
    (hk : EssentialKernel K D A L)
    (h0 : absoluteKL (jointVolume N d) (ρ 0) ≠ ∞) :
    ∃ q, ClosedFlow ρ q w e F f K D A L τ t := by
  obtain ⟨q, b, hb⟩ := h.traces hN hd ht hτ he hF hk h0
  exact ⟨q, hb.version h.measurable, h.closed hd ht hτ hF hk h0 hb, b, hb⟩

structure Comparison (ρ q : ℝ → (Fin N → Cell d) → ℝ) (r v : ℝ → Cell d → ℝ)
    (t : ℝ) : Prop where
  initial : particleKL (torusVolume d) (q 0) (v 0) = particleKL (torusVolume d) (ρ 0) (r 0)
  entropy : intervalKL q v t = essentialKL ρ r t
  marginals : ∀ k, intervalMarginalError k q v t = essentialMarginalError k ρ r t
  transfer : ∀ {δ : ℝ≥0∞} {U : ℝ → ℝ≥0∞}, δ ≠ ∞ → ContinuousOn U (Icc 0 t) →
    (∀ᵐ s ∂volume.restrict (Icc 0 t), particleKL (torusVolume d) (ρ s) (r s) + δ ≤ U s) →
    ∀ s ∈ Icc 0 t, particleKL (torusVolume d) (q s) (v s) + δ ≤ U s

theorem ClosedFlow.compare (h : ClosedFlow ρ q w e F f K D A L τ t)
    (hN : 0 < N) (hv : ReferenceVersion r v t c) : Comparison ρ q r v t := by
  obtain ⟨_, hb⟩ := h.traces
  have hp := h.solution.toProbabilityData.congr h.version.symm
  obtain ⟨hu, hm⟩ := hb.compare_suprema hN hp hv
  refine ⟨particleKL_congr h.version.initial.symm (ae_restrict_of_ae hv.initial), hu, hm, ?_⟩
  intro δ U hδ hc ha s hs
  exact (hb.essential hs).kl_add_le hN hs hp hv hb.measurable.of_uncurry_left
    (hb.nonneg s) (hb.mass s hs) hδ (hc s hs) ha

end JabinWang.Inviscid
