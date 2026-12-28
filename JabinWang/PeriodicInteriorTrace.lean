import JabinWang.PeriodicEquation
import JabinWang.TerminalTrace

/-!
# Time pairings on the half-open interval and their terminal values
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

variable {k g : Config N d → ℝ}

/-- Continuity before the final time. At the endpoint only specific
observables will be required to have a limit. -/
def LocalTrace (ρ : ℝ → Config N d → ℝ) (T : ℝ) : Prop :=
  ∀ φ, JointPeriodicTest φ →
    ContinuousOn (fun s => ∫ x, ρ s x * φ x ∂base N d) (Ico 0 T)

theorem local_of_joint (h : JointTraceContinuous ρ T) : LocalTrace ρ T :=
  fun _ hf => (h _ hf).mono Ico_subset_Icc_self

theorem LocalTrace.prefix (h : LocalTrace ρ T) (ht : t < T) :
    JointTraceContinuous ρ t :=
  fun _ hf => (h _ hf).mono (Icc_subset_Ico_right ht)

theorem LocalTrace.mono (h : LocalTrace ρ T) (ht : t ≤ T) :
    LocalTrace ρ t :=
  fun _ hf => (h _ hf).mono (Ico_subset_Ico_right ht)

theorem LocalTrace.integrable (h : LocalTrace ρ T)
    (hp : ∀ s ∈ Icc 0 T, ∀ x, 0 ≤ ρ s x)
    (hm : ∀ s ∈ Icc 0 T, (∫ x, ρ s x ∂base N d) = 1)
    (ht : t ∈ Icc 0 T) (hf : JointPeriodicTest φ) :
    IntervalIntegrable (fun s => ∫ x, ρ s x * φ x ∂base N d) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1,IntegrableOn,
    restrict_Ioc_eq_restrict_Icc,← restrict_Ico_eq_restrict_Icc]
  obtain ⟨B,hB⟩ := hf.2.2
  refine (integrable_const B).mono'
    ((h.mono ht.2 _ hf).aestronglyMeasurable measurableSet_Ico) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
  have hs' := Icc_subset_Icc_right ht.2 (Ico_subset_Icc_self hs)
  have hi := integrable_of_integral_eq_one (hm s hs')
  refine (norm_integral_le_of_norm_le (hi.mul_const B) (ae_of_all _ fun x => ?_)).trans_eq
    (by rw [integral_mul_const,hm s hs',one_mul])
  rw [norm_mul,Real.norm_of_nonneg (hp s hs' x),Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hB x) (hp s hs' x)

theorem BalanceOn.continuous (he : BalanceOn ρ b σ T φ) (ht : 0 ≤ T)
    (hi : IntervalIntegrable (fun s => ∫ x, ρ s x * generator b σ φ x ∂base N d) volume 0 T) :
    ContinuousOn (fun s => ∫ x, ρ s x * φ x ∂base N d) (Icc 0 T) := by
  have hc := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  rw [uIcc_of_le ht] at hc
  exact (continuousOn_const.add hc).congr fun s hs => he s hs

/-- Only the tested pairing needs a cluster value. The integral of the
weak generator fixes its endpoint and removes the choice of cluster. -/
theorem balance_at_cluster (ht : 0 ≤ T) (hf : JointPeriodicTest φ)
    (hc : TerminalCluster ρ (ρ T) T)
    (hi : IntervalIntegrable (fun s => ∫ x, ρ s x * generator b σ φ x ∂base N d) volume 0 T)
    (he : ∀ s ∈ Ico 0 T, BalanceOn ρ b σ s φ) : BalanceOn ρ b σ T φ := by
  intro s hs
  rcases hs.2.eq_or_lt with hst|hst
  · subst s
    obtain ⟨U,hU,hu⟩ := hc
    have hv := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
    rw [uIcc_of_le ht] at hv
    have hl := (hv T (right_mem_Icc.mpr ht)).tendsto.mono_left
      (hU.trans (nhdsWithin_mono _ Ico_subset_Icc_self))
    refine tendsto_nhds_unique_of_eventuallyEq (hu φ hf.1.continuous.measurable hf.2.2)
      (hl.const_add _) ?_
    filter_upwards [hU self_mem_nhdsWithin] with t ht'
    exact he t ht' t (right_mem_Icc.mpr ht'.1)
  exact he s ⟨hs.1,hst⟩ s (right_mem_Icc.mpr hs.1)

end PeriodicFlow

end JabinWang
