import Checks.RepulsionScale

/-!
# Exact observation thresholds for the repulsive interaction
-/

namespace JabinWang
namespace Checks.Repulsion

open MeasureTheory Set Finset Real RepulsivePotential
open scoped ENNReal RealInnerProductSpace ContDiff

variable {N d : ℕ} {σ T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E}

variable {p : (Fin N → Cell d) → ℝ} {k : ℕ} {j : Fin d} {e : Fin d → E}

open Filter
open scoped Topology

variable {m : ℕ → ℕ} {t u : ℕ → ℝ}
  {P : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ}
  {W : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell d) → E}

theorem slice_iff (he : Orthonormal ℝ e) (hσ : 0 < σ)
    (hp : ∀ N, 0 < N →
      Proposition1Solution (fun _ => 1) (P N) (W N) e 0 0 (interaction j) σ σ (t N))
    (hu : ∀ᶠ N in atTop, u N ∈ Icc 0 (t N))
    (hm : ∀ᶠ N in atTop, 0 < m N ∧ m N ≤ N) :
    Tendsto (fun N => marginalError (torusVolume d) (m N) (P N (u N)) (fun _ => 1))
      atTop (𝓝 0) ↔ Tendsto (fun N => (m N:ℝ) / N * (min (u N) 1)^2) atTop (𝓝 0) := by
  refine scale_iff (C := upperRate σ) (mul_pos (by norm_num : (0:ℝ) < 4) (lowerRate_pos hσ))
    (hu.mono fun _ h => h.1) (hm.mono fun _ h => h.1) ?_
  filter_upwards [hu,hm,eventually_gt_atTop 1] with N hs hk hn
  have h := hp N (zero_lt_one.trans hn)
  exact ⟨(marginal_lower he hσ h hn hs hk.1 (Fin.castLEEmb hk.2)).trans (marginal_le_error _),
    marginal_upper he hσ h hn hs hk.1⟩

theorem interval_iff (he : Orthonormal ℝ e) (hσ : 0 < σ)
    (hp : ∀ N, 0 < N →
      Proposition1Solution (fun _ => 1) (P N) (W N) e 0 0 (interaction j) σ σ (t N))
    (ht : ∀ᶠ N in atTop, 0 ≤ t N)
    (hm : ∀ᶠ N in atTop, 0 < m N ∧ m N ≤ N) :
    let R := fun N => (m N:ℝ) / N * (min (t N) 1)^2
    (Tendsto (fun N => intervalMarginalError (m N) (P N) (fun _ _ => 1) (t N))
      atTop (𝓝 0) ↔ Tendsto R atTop (𝓝 0)) ∧
    (Tendsto (fun N => essentialMarginalError (m N) (P N) (fun _ _ => 1) (t N))
      atTop (𝓝 0) ↔ Tendsto R atTop (𝓝 0)) := by
  intro R
  have heq : (fun N => intervalMarginalError (m N) (P N) (fun _ _ => 1) (t N)) =ᶠ[atTop]
      fun N => essentialMarginalError (m N) (P N) (fun _ _ => 1) (t N) :=
    (eventually_gt_atTop 0).mono fun N hn => interval_eq_essential (hp N hn) (m N)
  rw [← tendsto_congr' heq, and_self]
  refine scale_iff (C := upperRate σ) (mul_pos (by norm_num : (0:ℝ) < 4) (lowerRate_pos hσ))
    ht (hm.mono fun _ h => h.1) ?_
  filter_upwards [ht,hm,eventually_gt_atTop 1] with N hs hk hn
  exact interval_bounds he hσ (hp N (zero_lt_one.trans hn)) hn hs hk.1 hk.2

theorem fixed_time_scale (hs : 0 < s) (m : ℕ → ℕ) :
    Tendsto (fun N => (m N:ℝ) / N * (min s 1)^2) atTop (𝓝 0) ↔
      Tendsto (fun N => (m N:ℝ) / N) atTop (𝓝 0) := by
  constructor
  · intro h
    have hv : (min s 1)^2 ≠ 0 := by positivity
    have hh := h.div_const ((min s 1)^2)
    rw [zero_div] at hh
    exact hh.congr' (Eventually.of_forall fun N => mul_div_cancel_right₀ _ hv)
  · intro h
    simpa only [zero_mul] using h.mul_const ((min s 1)^2)

/-- The same threshold holds at every fixed positive time, in the
ordinary supremum and in the essential supremum. -/
theorem order_iff (he : Orthonormal ℝ e) (hσ : 0 < σ)
    (hp : ∀ N, 0 < N →
      Proposition1Solution (fun _ => 1) (P N) (W N) e 0 0 (interaction j) σ σ T)
    (hs : s ∈ Ioc 0 T)
    (hm : ∀ᶠ N in atTop, 0 < m N ∧ m N ≤ N) :
    let R := fun N => (m N:ℝ) / N
    (Tendsto (fun N => marginalError (torusVolume d) (m N) (P N s) (fun _ => 1))
      atTop (𝓝 0) ↔ Tendsto R atTop (𝓝 0)) ∧
    (Tendsto (fun N => intervalMarginalError (m N) (P N) (fun _ _ => 1) T)
      atTop (𝓝 0) ↔ Tendsto R atTop (𝓝 0)) ∧
    (Tendsto (fun N => essentialMarginalError (m N) (P N) (fun _ _ => 1) T)
      atTop (𝓝 0) ↔ Tendsto R atTop (𝓝 0)) := by
  have ht := hs.1.trans_le hs.2
  have hx := slice_iff (t := fun _ => T) (u := fun _ => s) he hσ hp
    (Eventually.of_forall fun _ => Ioc_subset_Icc_self hs) hm
  obtain ⟨hi,ha⟩ := interval_iff (t := fun _ => T) he hσ hp
    (Eventually.of_forall fun _ => ht.le) hm
  exact ⟨hx.trans (fixed_time_scale hs.1 m), hi.trans (fixed_time_scale ht m),
    ha.trans (fixed_time_scale ht m)⟩

end Checks.Repulsion

end JabinWang
