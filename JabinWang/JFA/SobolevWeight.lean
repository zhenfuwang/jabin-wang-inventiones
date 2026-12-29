import JabinWang.JFA.GeometricTail
import JabinWang.JFA.PhaseTranslation
import JabinWang.JFA.ScaleError

/-!
# Constructing an admissible weight from W¹,¹

Use the negative logarithm of the exponential envelope, smoothed once
at fixed scale. If the log density relative to this envelope is large,
a mollifier at a suitable scale misses at least half the density. The
L¹ approximation error at geometric scales gives the needed moment.
-/

namespace JabinWang.JFA
open MeasureTheory Set
noncomputable section

private theorem scale_excess {w q g A H L u : ℝ} {n d : ℕ}
    (ha : 0 < A) (hg : 0 < g) (hH : 0 < H) (hq : 0 ≤ q)
    (h1 : Real.log (2*A) + 2*L ≤ H) (h2 : d * Real.log 4 ≤ H)
    (hw : w - -Real.log g ≤ 2*L)
    (hu : u ≤ A * (((1/4:ℝ)^n)⁻¹ ^ d) * g)
    (hz : H * (n+1 : ℝ) < max (Real.log q + w) 0) :
    q ≤ 2 * ‖q-u‖ := by
  rcases hq.eq_or_lt with hq|hq
  · rw [← hq]; positivity
  have hp : 0 < H * (n+1 : ℝ) := by positivity
  have h := (lt_max_iff.mp hz).resolve_right (not_lt.mpr hp.le)
  have he : 2*A * ((4:ℝ)^n)^d * g < q := by
    rw [← Real.log_lt_log_iff (by positivity) hq, Real.log_mul (by positivity) hg.ne',
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    linarith only [h,hw,h1,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) n)]
  rw [← inv_pow,inv_div,div_one] at hu
  rw [Real.norm_eq_abs]
  linarith only [he,hu,le_abs_self (q-u)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]
  {m : Measure E} [m.IsAddHaarMeasure] {C : ℝ} {q : E → ℝ}

theorem Translation.weight (h : Translation m q C) (hc : 0 ≤ C) (hq : Density m q) :
    WeightData m q := by
  let P := lawOfDensity m q
  letI : IsProbabilityMeasure P := hq.probability
  obtain ⟨β,W,hw,hd⟩ := smooth_logWeight m P
  let A := envelopeFactor m
  let L := decay E
  let H := max 1 (max (Real.log (2*A) + 2*L) (Module.finrank ℝ E * Real.log 4))
  have hH : 0 < H := zero_lt_one.trans_le (le_max_left _ _)
  let r := fun n : ℕ => (1/4 : ℝ)^n
  have hr (n) : 0 < r n := by unfold r; positivity
  have hr1 (n) : r n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  let e := fun n z => 2 * ‖q z - smoothAt m (hr n) q z‖
  have hi (n) : Integrable (e n) m :=
    (hq.integrable.sub (smoothAt_L1 hq.integrable (hr n))).norm.const_mul _
  have hb (n) : (∫ z, e n z ∂m) ≤ 4*C * (1/4 : ℝ)^n := by
    unfold e
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (h.error hc hq (hr n)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    unfold r
    ring
  have hm : Measurable (excess q W) :=
    (hq.measurable.log.add hw.measurable).max measurable_const
  refine ⟨W,L,β,_,_,hw,exp_of_geometric_errors hq hm (fun _ => le_max_right _ _)
    hH (by positivity : 0 ≤ 4*C) hi (fun n z => by unfold e; positivity) hb ?_⟩
  intro n z hz
  have hdist := hd z
  rw [Real.dist_eq,logWeight] at hdist
  exact scale_excess (envelopeFactor_pos m) (envelope_mem P (decay_pos E).le z).1
    hH (hq.nonneg _) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _)) (le_trans (le_abs_self _) hdist)
    (smoothAt_envelope hq (hr n) (hr1 n) z) hz

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {d : ℕ} {e : OrthonormalBasis (Fin d) ℝ V} {μ : Measure (Phase V)} [μ.IsAddHaarMeasure]
  {f : ℝ → Phase V → ℝ} {K : V → V → V} {X : Point V → V} {S : ℝ → Phase V → V}
  {σ T : ℝ}

/-- In particular no extra decay or moment is needed at the initial trace. -/
theorem StrongVlasov.weight (hf : StrongVlasov μ K e f X S σ T)
    (hc : TestContinuity μ f T) (hi : GradientMass μ f X S T) : WeightData μ (f 0) := by
  obtain ⟨_,hC,ht⟩ := hf.translation hc hi
  have hs := left_mem_Icc.mpr hf.positive.le
  exact (ht 0 hs).weight hC (hf.path.density 0 hs)

end
end JabinWang.JFA
