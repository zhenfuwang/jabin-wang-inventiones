import JabinWang.FormSmoothing

/-!
# Closure of the approximable potentials under bounded corrections
-/

namespace JabinWang

open MeasureTheory Real Filter Set
open scoped ENNReal Topology ContDiff

variable {d : ℕ} {k g f φ : Cell d → ℝ} {p r A B C ε : ℝ}

theorem FormApproximable.sub (h : FormApproximable k) (h' : FormApproximable g) :
    FormApproximable (fun x => k x - g x) := by
  intro ε hε
  obtain ⟨u,hm,hp,⟨M,hM⟩,hb⟩ := h (ε/2) (half_pos hε)
  obtain ⟨v,hn,hq,⟨L,hL⟩,hc⟩ := h' (ε/2) (half_pos hε)
  refine ⟨fun x => u x - v x,hm.sub hn,fun a => (hp a).sub (hq a),
    ⟨M + L,fun x => (norm_sub_le _ _).trans (add_le_add (hM x) (hL x))⟩,?_⟩
  have he (x) : k x - g x - (u x - v x) = (k x - u x) + (v x - g x) := by ring
  simp only [he]
  simpa only [add_halves] using hb.add hc.swap

theorem FormApproximable.of_top (hd : 1 < d) (hm : Measurable k)
    (hp : ∀ a : Fin d → ℤ, Function.Periodic k (fun i => (a i : ℝ)))
    (hi : MemLp k ∞ (torusVolume d)) : FormApproximable k := by
  have hd' : (1:ℝ) < d := by exact_mod_cast hd
  exact of_memLp hd hd' (by linarith) hm hp (hi.mono_exponent le_top)

theorem FormApproximable.multiplier (h : FormApproximable k) : FormMultiplier k := by
  obtain ⟨u,hm,_,⟨M,hM⟩,hb⟩ := h 1 one_pos
  have hM' : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hc := FormBound.of_bound hm.aestronglyMeasurable hM' (ae_of_all _ hM)
  exact ⟨_,by simpa only [sub_add_cancel] using hb.add hc⟩

theorem FormApproximation.difference {u : ℕ → Cell d → ℝ} (h : FormApproximation u k)
    (g : Cell d → ℝ) :
    FormApproximation (fun n x => u n x - g x) (fun x => k x - g x) := by
  intro ε hε
  simpa only [sub_sub_sub_cancel_right] using h _ hε

end JabinWang
