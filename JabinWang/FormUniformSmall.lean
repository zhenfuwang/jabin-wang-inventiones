import JabinWang.FormHighSplit
import JabinWang.FormLine

/-!
# Small dominated errors in the quadratic form norm
-/

namespace JabinWang

open MeasureTheory Set Filter Real Finset EnergyTest
open scoped ENNReal Topology ContDiff

noncomputable section

variable {d : ℕ} {φ k g : Cell d → ℝ} {a b A B C ε δ : ℝ}

/-- An arbitrary portion of the potential which has small integral
has small quadratic form norm, uniformly in the portion. -/
theorem InfinitesimalForm.uniform_small (h : InfinitesimalForm k) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ g : Cell d → ℝ, Integrable g (torusVolume d) →
      (∀ᵐ x ∂torusVolume d, |g x| ≤ |k x|) →
      (∫ x, |g x| ∂torusVolume d) ≤ η → FormBound g ε := by
  rcases le_or_gt d 1 with hd|hd
  · exact ⟨ε/2,half_pos hε,fun _ hi _ he => FormBound.low_dimension hd hi he⟩
  obtain ⟨δ,hδ,hu⟩ := small_high hd h (half_pos hε)
  refine ⟨δ*ε/8,by positivity,fun g hi he hv => ⟨hε.le,hi,fun φ hφ => ?_⟩⟩
  rcases (cost_nonneg φ).eq_or_lt with hz|hp
  · obtain ⟨_,hB⟩ := (h.mono hi.aestronglyMeasurable he).multiplier
    exact (hB.test _ hφ).trans_eq (by rw [← hz,mul_zero,mul_zero])
  let a := √(cost φ / δ)
  have ha : 0 < a := by unfold a; positivity
  have hh : δ * a ^ 2 = cost φ := by
    rw [show a ^ 2 = cost φ / δ from Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hδ.ne']
  refine (split_high hi h.integrable he hφ ha).trans ?_
  refine (add_le_add (hu φ hφ a ha hh.ge) (mul_le_mul_of_nonneg_left hv
    (by positivity : 0 ≤ 4*a^2))).trans_eq ?_
  rw [← hh]
  ring

theorem InfinitesimalForm.dominated_limit (h : InfinitesimalForm k)
    {u : ℕ → Cell d → ℝ} (hi : ∀ n, Integrable (fun x => u n x - g x) (torusVolume d))
    (he : ∀ n, ∀ᵐ x ∂torusVolume d, |u n x - g x| ≤ |k x|)
    (ht : Tendsto (fun n => ∫ x, ‖u n x - g x‖ ∂torusVolume d) atTop (𝓝 0)) :
    FormApproximation u g := by
  intro ε hε
  obtain ⟨η,hη,hu⟩ := h.uniform_small hε
  filter_upwards [ht.eventually (gt_mem_nhds hη)] with n hn
  exact hu _ (hi n) (he n) (le_of_lt hn)

open Existence

theorem InfinitesimalForm.truncations (h : InfinitesimalForm k) (hm : Measurable k) :
    FormApproximation (truncate k) k := by
  refine h.dominated_limit (fun n => (truncate_integrable hm h.integrable n).sub h.integrable)
    (fun n => ae_of_all _ fun x => ?_) ?_
  · unfold truncate
    split <;> simp
  simpa only [norm_sub_rev] using truncate_tail hm h.integrable

theorem formApproximable_iff_infinitesimal (hm : Measurable k)
    (hp : ∀ b : Fin d → ℤ, Function.Periodic k (fun j => (b j : ℝ))) :
    FormApproximable k ↔ InfinitesimalForm k :=
  ⟨FormApproximable.infinitesimal,fun h => (h.truncations hm).approximable
    (fun n => truncate_top hm n _) hm hp⟩

end

end JabinWang
