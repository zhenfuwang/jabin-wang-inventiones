import JabinWang.AbsoluteRate
import JabinWang.CommonTraces

/-!
# The nonnegative difference in the entropy inequality

The right side of (8), with the Fisher integral subtracted, is an
absolutely continuous function. The difference between this function
and the entropy is independent of the reference. It is upper
semicontinuous and vanishes continuously at the initial time.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def entropyDefect (q : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E)
    (f : Cell d → ℝ) (κ : KernelDistribution d) (σN s : ℝ) : ℝ :=
  entropyCeiling q w f κ σN s -
    logPairing (Measure.pi fun _ => torusVolume d) (q s) (q s)

/-- No monotonicity of the defect is imposed by the initial-time form of (8). -/
structure EntropyDefect (D : ℝ → ℝ) (t : ℝ) : Prop where
  initial : D 0 = 0
  nonneg : ∀ s ∈ Icc 0 t, 0 ≤ D s
  usc : UpperSemicontinuousOn D (Icc 0 t)

theorem EntropyDefect.continuous_initial {D : ℝ → ℝ} {t : ℝ} (h : EntropyDefect D t)
    (ht : 0 ≤ t) : ContinuousWithinAt D (Icc 0 t) 0 := by
  refine tendsto_order.2 ⟨fun b hb => ?_, h.usc 0 (left_mem_Icc.mpr ht)⟩
  rw [h.initial] at hb
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact hb.trans_le (h.nonneg s hs)

theorem upperSemicontinuousOn_difference {a b : ℝ → ℝ} {S : Set ℝ}
    (ha : ContinuousOn a S) (hb : LowerSemicontinuousOn b S) :
    UpperSemicontinuousOn (fun s => a s - b s) S := by
  intro s hs y hy
  obtain ⟨z, hz, hz'⟩ := exists_between (sub_lt_comm.mp hy)
  filter_upwards [(ha s hs).eventually (gt_mem_nhds (show a s < z + y by linarith)),
    hb s hs z hz'] with u hu hv
  change a u < z + y at hu
  exact sub_lt_iff_lt_add'.mpr (hu.trans (by linarith))

variable {ρ q : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {t σN : ℝ}

theorem ClosedTraces.absolute_lsc {B : ℝ → ℝ}
    (h : ClosedTraces ρ q (fun _ _ => 1) t B) (hN : 0 < N) :
    LowerSemicontinuousOn (fun s =>
      logPairing (Measure.pi fun _ => torusVolume d) (q s) (q s)) (Icc 0 t) := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  intro s hs b hb
  have hl := h.lsc s hs (b / N)
  simpa [particleEntropy, normalizedRelativeEntropy, logPairing, productDensity,
    div_lt_div_iff_of_pos_right hn] using hl (by
      simpa [particleEntropy, normalizedRelativeEntropy, logPairing, productDensity,
        div_lt_div_iff_of_pos_right hn] using hb)

theorem EndpointSolution.production (hN : 0 < N) (ht : 0 < t) (hσN : 0 < σN)
    (e : OrthonormalBasis (Fin d) ℝ E) (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (h : EndpointSolution ρ q w e F f κ σN t) :
    let g := absoluteRate (densityScore q w) e f (kernelVector hk hd) σN
    Integrable g (particleLaw (Measure.pi fun _ => torusVolume d) q t) ∧
    IntegralBalance (entropyCeiling q w f κ σN) (particlePairing q g) t ∧
    EntropyDefect (entropyDefect q w f κ σN) t := by
  intro g
  have hi := h.version.initial_absolute.symm.trans_ne h0
  have hs := h.solution.interior ht hσN e hk hd hF.measurable hi
  have ha := h.solution.finiteAt hi
  obtain ⟨hg, hz, hb⟩ := hs.testing.ceiling_balance ht.le e.orthonormal
    (kernelSplit_chosen hk hd) hF (ha t (right_mem_Icc.mpr ht.le)).fisher σN
  obtain ⟨_, htr⟩ := h.traces
  have hc := (hb.ac ht.le).continuousOn
  rw [uIcc_of_le ht.le] at hc
  refine ⟨hg, hb, ⟨sub_eq_zero.mpr hz, fun s hst => ?_,
    upperSemicontinuousOn_difference hc (htr.absolute_lsc hN)⟩⟩
  exact sub_nonneg.mpr ((kernelDissipation_iff_ceiling hs.measurable hs.nonneg).mp
    (ha s hst).dissipation)

end JabinWang
