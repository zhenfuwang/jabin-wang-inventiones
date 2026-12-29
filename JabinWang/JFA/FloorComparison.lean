import JabinWang.JFA.LogLimit

/-!
# Two successive time comparisons

A preliminary, possibly nonuniform in N, estimate justifies removal of
the logarithmic floor. The second estimate uses the centered interaction
and has constants independent of N. The first constants do not occur in
the conclusion.
-/

namespace JabinWang.JFA

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

variable {g : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {T t C : ℝ}

/-- Dominated convergence on every initial subinterval, including
integrability of the limit. -/
theorem time_dominated (ht : t ∈ Icc 0 T)
    (hi : ∀ n, IntervalIntegrable (g n) volume 0 T)
    (hb : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ n, ‖g n s‖ ≤ C)
    (hl : ∀ᵐ s ∂volume.restrict (Icc 0 T), Tendsto (fun n => g n s) atTop (𝓝 (f s))) :
    IntervalIntegrable f volume 0 t ∧
    Tendsto (fun n => ∫ s in (0 : ℝ)..t, g n s) atTop (𝓝 (∫ s in (0 : ℝ)..t, f s)) := by
  have hs : Ioc (0 : ℝ) t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have hm n := ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
    (restrict_interval (hi n) ht)).aestronglyMeasurable
  have hlim := ae_restrict_of_ae_restrict_of_subset hs hl
  have hn := ae_restrict_of_ae_restrict_of_subset hs hb
  have hc : Integrable (fun _ => C) (volume.restrict (Ioc 0 t)) := integrable_const _
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    refine hc.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm hlim) ?_
    filter_upwards [hn,hlim] with s hs hl'
    exact le_of_tendsto' hl'.norm hs
  · simp only [intervalIntegral.integral_of_le ht.1]
    exact tendsto_integral_of_dominated_convergence _ hm hc
      (fun n => hn.mono fun _ h => h n) hlim

variable {Y : Type*} [MeasurableSpace Y] {m : Measure Y}
  {p q : ℝ → Y → ℝ} {R : ℕ → ℝ → Y → ℝ} {w : ℕ → ℝ → ℝ} {W : ℝ → ℝ}
  {B A K c L d : ℝ}

/-- The difference of the Boltzmann functional and the regularized log
test. For infinite reference volume this expression can be negative. -/
def cutEntropy (m : Measure Y) (p : ℝ → Y → ℝ) (R : ℕ → ℝ → Y → ℝ) (n : ℕ) (t : ℝ) :=
  logMean m (p t) (p t) - logMean m (p t) (R n t)

/-- No integrability of the limiting log test is assumed at this trace. -/
structure CutAt (m : Measure Y) (p q : ℝ → Y → ℝ) (R : ℕ → ℝ → Y → ℝ)
    (w : ℕ → ℝ → ℝ) (B A t : ℝ) : Prop where
  left : Density m (p t)
  right : Density m (q t)
  self : Integrable (fun y => Real.log (p t y)) (laws m p t)
  floors : Floors (q t) (fun n => R n t) B
  bound : ∀ n, cutEntropy m p R n t ≤ A - (∫ s in (0 : ℝ)..t, w n s)

/-- The coarse estimate may depend on the particle count. The final
interaction bound is needed only for the unregularized score. -/
structure CutComparison (m : Measure Y) (p q : ℝ → Y → ℝ) (R : ℕ → ℝ → Y → ℝ)
    (w : ℕ → ℝ → ℝ) (W : ℝ → ℝ) (B A K c T : ℝ) : Prop where
  nonneg : 0 ≤ K
  shift : 0 ≤ A + c
  integrable : ∀ n, IntervalIntegrable (w n) volume 0 T
  traces : ∀ᵐ s ∂volume.restrict (Icc 0 T), CutAt m p q R w B A s
  coarse : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ n, ‖w n s‖ ≤ K * (cutEntropy m p R n s + c)
  limit : ∀ᵐ s ∂volume.restrict (Icc 0 T), LogPair m (p s) (q s) →
    Tendsto (fun n => w n s) atTop (𝓝 (W s))

namespace CutComparison

variable (h : CutComparison m p q R w W B A K c T)
include h

theorem first_bound (ht : t ∈ Icc 0 T) (he : CutAt m p q R w B A t) (n : ℕ) :
    cutEntropy m p R n t + c ≤ Real.exp (K * T) * (A + c) := by
  refine le_trans (b := Real.exp (K * t) * (A + c))
    (trace_gronwall ht.1 h.nonneg (restrict_interval (h.integrable n) ht) ?_ (he.bound n))
    (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 h.nonneg)) h.shift)
  refine restrict_time ?_ ht
  filter_upwards [h.traces,h.coarse] with s hs hb
  exact ⟨hs.bound n, (neg_le_abs _).trans (hb n)⟩

theorem pair (ht : t ∈ Icc 0 T) (he : CutAt m p q R w B A t) : LogPair m (p t) (q t) :=
  (he.floors.recover he.left he.right he.self
    (C := Real.exp (K * T) * (A + c) - c)
    (fun n => le_sub_iff_add_le.mpr (h.first_bound ht he n))).1

theorem work_limit (ht : t ∈ Icc 0 T) :
    IntervalIntegrable W volume 0 t ∧
    Tendsto (fun n => ∫ s in (0 : ℝ)..t, w n s) atTop (𝓝 (∫ s in (0 : ℝ)..t, W s)) := by
  refine time_dominated (C := K * (Real.exp (K * T) * (A + c))) ht h.integrable ?_ ?_
  · filter_upwards [h.traces,h.coarse,ae_restrict_mem measurableSet_Icc] with s hs hb hst
    intro n
    exact (hb n).trans (mul_le_mul_of_nonneg_left (h.first_bound hst hs n) h.nonneg)
  · filter_upwards [h.traces,h.limit,ae_restrict_mem measurableSet_Icc] with s hs hl hst
    exact hl (h.pair hst hs)

theorem remove (ht : t ∈ Icc 0 T) (he : CutAt m p q R w B A t) :
    entropy m p q t ≤ A - (∫ s in (0 : ℝ)..t, W s) := by
  have hp := h.pair ht he
  rw [entropy, hp.entropy_eq]
  exact le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub (he.floors.mean_limit hp))
    (tendsto_const_nhds.sub (h.work_limit ht).2) he.bound

/-- Final estimate, independent of the preliminary constants K and c. -/
theorem sharp (ht : t ∈ Icc 0 T) (he : CutAt m p q R w B A t) (hL : 0 ≤ L)
    (hW : ∀ᵐ s ∂volume.restrict (Icc 0 T), LogPair m (p s) (q s) →
      -W s ≤ L * (entropy m p q s + d)) :
    LogPair m (p t) (q t) ∧ entropy m p q t + d ≤ Real.exp (L * t) * (A + d) := by
  refine ⟨h.pair ht he, trace_gronwall ht.1 hL (h.work_limit ht).1 ?_ (h.remove ht he)⟩
  refine restrict_time ?_ ht
  filter_upwards [h.traces,hW,ae_restrict_mem measurableSet_Icc] with s hs hw hst
  exact ⟨h.remove hst hs, hw (h.pair hst hs)⟩

end CutComparison
end
end JabinWang.JFA
