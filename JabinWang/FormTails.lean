import JabinWang.FormDifference
import JabinWang.SkewPotential

/-!
# Vanishing tails and domination for approximable potentials
-/

namespace JabinWang

open MeasureTheory Real Filter Set
open scoped ENNReal Topology ContDiff

variable {d : ℕ} {k g f φ : Cell d → ℝ} {p r A B C ε : ℝ}

open Existence

/-- A small form and a bounded function dominate the potential.
Cutting off the potential itself then gives convergence in form norm. -/
theorem FormApproximation.of_majorants (hm : Measurable k)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (g : Cell d → ℝ) (M : ℝ), FormBound g ε ∧
      ∀ᵐ x ∂torusVolume d, |k x| ≤ M + |g x|) :
    FormApproximation (truncate k) k := by
  intro ε hε
  obtain ⟨g,M,hg,hM⟩ := h _ (half_pos hε)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2 * M))] with n hn
  have hb : FormBound (fun x => 2 * g x) ε := by
    simpa only [abs_of_pos (by norm_num : (0:ℝ) < 2),mul_div_cancel₀ ε
      (by norm_num : (2:ℝ) ≠ 0)] using hg.const_mul 2
  refine hb.mono ((truncate_measurable hm n).sub hm).aestronglyMeasurable ?_
  filter_upwards [hM] with x hx
  unfold truncate
  split
  · simp
  next h' =>
    rw [Real.norm_eq_abs,not_lt] at h'
    rw [zero_sub,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hx,hn,h']

theorem FormApproximation.approximable {u : ℕ → Cell d → ℝ} (h : FormApproximation u k)
    (hu : ∀ n, MemLp (u n) ⊤ (torusVolume d)) (hm : Measurable k)
    (hp : ∀ a : Fin d → ℤ, Function.Periodic k (fun i => (a i : ℝ))) :
    FormApproximable k := by
  have ht : FormApproximation (truncate k) k := by
    refine of_majorants hm fun δ hδ => ?_
    obtain ⟨n,hn⟩ := (h δ hδ).exists
    refine ⟨_,(eLpNorm (u n) ⊤ (torusVolume d)).toReal,hn,?_⟩
    filter_upwards [cell_linf_bound (hu n)] with x hx
    have ht := abs_add_le (u n x) (k x - u n x)
    rw [add_sub_cancel,abs_sub_comm] at ht
    exact ht.trans (add_le_add hx le_rfl)
  intro ε hε
  obtain ⟨n,hn⟩ := (ht ε hε).exists
  exact ⟨_,truncate_measurable hm n,fun a x => by simp only [truncate,hp a x],
    ⟨_,truncate_bound k n⟩,hn.swap⟩

theorem FormApproximable.truncations (h : FormApproximable k) (hm : Measurable g)
    (hkg : ∀ᵐ x ∂torusVolume d, |g x| ≤ |k x|) :
    FormApproximation (truncate g) g := by
  refine FormApproximation.of_majorants hm fun ε hε => ?_
  obtain ⟨u,_,_,⟨M,hM⟩,hu⟩ := h ε hε
  refine ⟨_,M,hu,?_⟩
  filter_upwards [hkg] with x hx
  rw [add_comm]
  have ht := abs_add_le (k x - u x) (u x)
  rw [sub_add_cancel] at ht
  exact hx.trans (ht.trans (add_le_add le_rfl (hM x)))

theorem FormApproximable.mono (h : FormApproximable k) (hm : Measurable g)
    (hp : ∀ a : Fin d → ℤ, Function.Periodic g (fun i => (a i : ℝ)))
    (hkg : ∀ᵐ x ∂torusVolume d, |g x| ≤ |k x|) : FormApproximable g :=
  (h.truncations hm hkg).approximable (fun n => truncate_top hm n _) hm hp

end JabinWang
