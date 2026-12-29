import JabinWang.JFA.EmpiricalTail
import Mathlib.Analysis.PSeries

/-!
# Weak neighborhoods and small exceptional probabilities

A filter of sets whose complements have probability O(rₙ) lets us use
the defining property of weak convergence with no enumeration of tests.
Only passage to almost sure convergence uses a countable local basis.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

variable {Y : ℕ → Type*} [∀ n, MeasurableSpace (Y n)] {W : Type*}

/-- Sets that contain the observation except for an event of order rₙ.
The underlying sample spaces can vary with n. -/
def deviation (P : ∀ n, Measure (Y n)) (f : ∀ n, Y n → W) (r : ℕ → ℝ) : Filter W where
  sets := {s | ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
    P n {y | f n y ∉ s} ≤ ENNReal.ofReal C * ENNReal.ofReal (r n)}
  univ_sets := ⟨0,le_rfl,Eventually.of_forall fun n => by simp⟩
  sets_of_superset := by
    rintro s t ⟨C,hC,h⟩ hst
    exact ⟨C,hC,h.mono fun n hn =>
      (measure_mono (show {y | f n y ∉ t} ⊆ {y | f n y ∉ s} from
        fun _ hx hs => hx (hst hs))).trans hn⟩
  inter_sets := by
    rintro s t ⟨C,hC,h⟩ ⟨D,hD,g⟩
    refine ⟨C+D,add_nonneg hC hD,?_⟩
    filter_upwards [h,g] with n hn gn
    rw [ENNReal.ofReal_add hC hD,add_mul]
    refine le_trans ?_ ((measure_union_le _ _).trans (add_le_add hn gn))
    apply measure_mono
    intro y hy
    exact not_and_or.mp hy

variable {P : ∀ n, Measure (Y n)} {f : ∀ n, Y n → W} {r : ℕ → ℝ} {s : Set W}

theorem deviation_probability (hs : s ∈ deviation P f r) (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => P n {y | f n y ∉ s}) atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := hs
  have hb := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) (ENNReal.tendsto_ofReal hr)
    (Or.inr ENNReal.ofReal_ne_top)
  rw [ENNReal.ofReal_zero,mul_zero] at hb
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => zero_le _) h

/-- Borel-Cantelli on any common realization. Independence between
different system sizes is unnecessary. -/
theorem deviation_eventually {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ∀ n, Ω → Y n} (hx : ∀ᶠ n in atTop, MeasurePreserving (X n) μ (P n))
    (hs : s ∈ deviation P f r) {u : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    (hr : Summable (fun n => |r (u n)|)) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, f (u n) (X (u n) ω) ∈ s := by
  obtain ⟨C,hC,h⟩ := hs
  let A (n : ℕ) := {ω | f (u n) (X (u n) ω) ∉ s}
  have hh : Summable (fun n => μ.real (A n)) := by
    refine (hr.mul_left C).of_norm_bounded_eventually_nat ?_
    filter_upwards [hu.eventually hx,hu.eventually h] with n hn hb
    have ha : μ (A n) ≤ ENNReal.ofReal (C * |r (u n)|) := by
      rw [ENNReal.ofReal_mul hC]
      exact ((hn.measure_preimage_le {y | f (u n) y ∉ s}).trans hb).trans
        (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (le_abs_self _)) (zero_le _))
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ha).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have ha : ∑' n, μ (A n) ≠ ∞ := by
    have eq (n : ℕ) : ENNReal.ofReal (μ.real (A n)) = μ (A n) := ofReal_measureReal
    simpa only [eq] using hh.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem ha] with ω hω
  exact hω.mono fun _ h' => not_not.mp h'

theorem deviation_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ∀ n, Ω → Y n} (hx : ∀ᶠ n in atTop, MeasurePreserving (X n) μ (P n))
    [TopologicalSpace W] [FirstCountableTopology W] {w : W}
    (hf : deviation P f r ≤ 𝓝 w) {u : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    (hr : Summable (fun n => |r (u n)|)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => f (u n) (X (u n) ω)) atTop (𝓝 w) := by
  obtain ⟨U,hU⟩ := (𝓝 w).exists_antitone_basis
  have h := ae_all_iff.mpr fun i => deviation_eventually hx (hf (hU.mem i)) hu hr
  filter_upwards [h] with ω hω
  exact hU.toHasBasis.tendsto_right_iff.mpr fun i _ => hω i

theorem summable_extraction (hr : Tendsto r atTop (𝓝 0)) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ Summable (fun n => |r (u n)|) := by
  have hh (n : ℕ) : ∀ᶠ k in atTop, |r k| ≤ (1/2 : ℝ)^n :=
    hr.abs.eventually (ge_mem_nhds (by rw [abs_zero]; positivity))
  obtain ⟨u,hu,h⟩ := extraction_forall_of_eventually hh
  exact ⟨u,hu,Summable.of_nonneg_of_le (fun _ => abs_nonneg _) h
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))⟩

end
end JabinWang.JFA
