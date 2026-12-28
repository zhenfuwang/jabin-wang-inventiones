import JabinWang.EntropyBudgetSeries
import JabinWang.ShearSpeed

/-!
# A small nonnegative speed dominating a sequence of periodic tests
-/

namespace JabinWang

open MeasureTheory Filter Real
open scoped ENNReal Topology

noncomputable section

namespace Shear

variable {m : ℕ} {a : ℝ}

open EntropyTests

theorem small_series (ha : 0 < a) (v : ℕ → Cell m → ℝ)
    (hv : ∀ n, PeriodicTest (v n)) (hn : ∀ n x, 0 ≤ v n x)
    (hb : ∀ n, (∫ x, v n x ∂torusVolume m) ≤ share a n) :
    ∃ g : Cell m → ℝ, Speed g ∧ (∀ x, 0 ≤ g x) ∧
      (∫ x, g x ∂torusVolume m) ≤ a ∧ ∀ n, v n ≤ᵐ[torusVolume m] g := by
  let f n x := ENNReal.ofReal (v n x)
  let V x := ∑' n, f n x
  have hm (n) : Measurable (f n) := (hv n).1.continuous.measurable.ennreal_ofReal
  have hV : Measurable V := Measurable.ennreal_tsum hm
  have hi : (∫⁻ x, V x ∂torusVolume m) ≤ ENNReal.ofReal a := by
    unfold V
    rw [lintegral_tsum (fun n => (hm n).aemeasurable),ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun n => ?_
    have he (j) : (∫⁻ x, f j x ∂torusVolume m) ≤ ENNReal.ofReal (share a j) :=
      (ofReal_integral_eq_lintegral_ofReal (hv j).integrable (ae_of_all _ (hn j))).symm.trans_le
        (ENNReal.ofReal_le_ofReal (hb j))
    refine (Finset.sum_le_sum fun j _ => he j).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => (share_pos ha j).le)]
    exact ENNReal.ofReal_le_ofReal (share_sum ha n)
  have hf := (hi.trans_lt ENNReal.ofReal_lt_top).ne
  let g x := (V x).toReal
  have hg : Measurable g := hV.ennreal_toReal
  have h₀ (x) : 0 ≤ g x := ENNReal.toReal_nonneg
  have hp (z : Fin m → ℤ) : Function.Periodic g (fun j => (z j : ℝ)) := by
    intro x
    simp only [g,V,f,fun j => (hv j).2 z x]
  refine ⟨g,⟨hg,hp,integrable_toReal_of_lintegral_ne_top hV.aemeasurable hf⟩,h₀,?_,fun n => ?_⟩
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h₀) hg.aestronglyMeasurable]
    apply ENNReal.toReal_le_of_le_ofReal ha.le
    have he : (fun x => ENNReal.ofReal (g x)) =ᵐ[torusVolume m] V :=
      (ae_lt_top hV hf).mono fun _ hx => ENNReal.ofReal_toReal hx.ne
    exact (lintegral_congr_ae he).trans_le hi
  filter_upwards [ae_lt_top hV hf] with x hx
  have he : f n x ≤ V x := ENNReal.le_tsum n
  simpa only [g,f,ENNReal.toReal_ofReal (hn n x)] using ENNReal.toReal_mono hx.ne he

end Shear

end

end JabinWang
