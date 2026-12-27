import JabinWang.StrongTrace

/-!
# Strong attainment of the initial data in Definition 2

Nothing is assumed about lower bounds on the particle density or
its continuity in time. The same result applies at a time of equality
in (8) whenever the weak trace is unique there.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {s t σ σN c : ℝ} {S : Set ℝ}

theorem EntropyDefect.continuous_of_zero {D : ℝ → ℝ} (h : EntropyDefect D t)
    (hs : s ∈ Icc 0 t) (hz : D s = 0) : ContinuousWithinAt D (Icc 0 t) s := by
  refine tendsto_order.2 ⟨fun b hb => ?_, h.usc s hs⟩
  rw [hz] at hb
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact hb.trans_le (h.nonneg u hu)

namespace EndpointSolution

variable (hN : 0 < N) (ht : 0 < t) (hσN : 0 < σN)
  (e : OrthonormalBasis (Fin d) ℝ E)
  (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
  (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
  (h : EndpointSolution ρ q w e F f κ σN t)
include hN ht hσN hk hd hF h0 h

theorem strong_of_continuous_defect (hs : s ∈ Icc 0 t) (hi : s = t → ParticleCurrent ρ F t)
    (hc : ContinuousWithinAt (entropyDefect q w f κ σN) (Icc 0 t) s) :
    StrongTraceAt ρ q t s (q s) := by
  obtain ⟨_, htr⟩ := h.traces
  have ha := h.absolute_balance hN ht hσN e hk hd hF h0
  exact htr.strong_of_entropy_continuous ht hs (fun he => h.limit (hi he))
    (ha.continuous_of_continuous_defect hs hc)

theorem strong_of_equality (hs : s ∈ Icc 0 t) (hi : s = t → ParticleCurrent ρ F t)
    (hz : entropyDefect q w f κ σN s = 0) : StrongTraceAt ρ q t s (q s) :=
  h.strong_of_continuous_defect hN ht hσN e hk hd hF h0 hs hi
    ((h.absolute_balance hN ht hσN e hk hd hF h0).defect.continuous_of_zero hs hz)

theorem strong_initial : StrongTraceAt ρ q t 0 (ρ 0) := by
  have ha := h.absolute_balance hN ht hσN e hk hd hF h0
  exact (h.strong_of_equality hN ht hσN e hk hd hF h0 (left_mem_Icc.mpr ht.le)
    (fun he => (ht.ne he).elim) ha.defect.initial).congr h.version.initial.symm

theorem relative_continuous_of_defect (hc : 0 < c) (hr : TorusReference r t c S)
    (hp : referenceExponent d ∈ S) (heq : CompactFluxEquation κ F r e σ t)
    (hv : ReferenceVersion r v t c) (hs : s ∈ Icc 0 t)
    (ha : ContinuousWithinAt (entropyDefect q w f κ σN) (Icc 0 t) s) :
    ContinuousWithinAt (fun u => particleEntropy (torusVolume d) (q u) (v u)) (Icc 0 t) s := by
  obtain ⟨_, _, _, _, _, hb⟩ := h.relative_balance hN ht hσN hc e hk hd hF h0 hr hp heq
  have hh := (hb v hv).continuous_of_continuous_defect hs ha
  simpa only [mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hN : (0 : ℝ) < N).ne'] using
    hh.div_const (N : ℝ)

theorem relative_continuous_initial (hc : 0 < c) (hr : TorusReference r t c S)
    (hp : referenceExponent d ∈ S) (heq : CompactFluxEquation κ F r e σ t)
    (hv : ReferenceVersion r v t c) :
    ContinuousWithinAt (fun u => particleEntropy (torusVolume d) (q u) (v u)) (Icc 0 t) 0 :=
  h.relative_continuous_of_defect hN ht hσN e hk hd hF h0 hc hr hp heq hv
    (left_mem_Icc.mpr ht.le) ((h.absolute_balance hN ht hσN e hk hd hF h0).defect.continuous_initial ht.le)

end EndpointSolution

end JabinWang
