import JabinWang.Coordinates
import JabinWang.Partition

/-!
# The diagonal correction in the expected empirical interaction
-/

namespace JabinWang
open MeasureTheory Finset Filter
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {N : ℕ}
  {p g : X → ℝ} {K : X → X → ℝ} {B : ℝ}

noncomputable def populationInteraction (ν : Measure X) (K : X → X → ℝ) :=
  ∫ z, Function.uncurry K z ∂ν.prod ν

noncomputable def meanDiagonal (ν : Measure X) (K : X → X → ℝ) :=
  ∫ x, K x x ∂ν

theorem populationInteraction_integrable (hK : Measurable (Function.uncurry K))
    (hg : Integrable g ν) (hb : ∀ᵐ x ∂ν, ∀ y, |K x y| ≤ g x) :
    Integrable (Function.uncurry K) (ν.prod ν) := by
  refine (hg.comp_fst ν).mono' hK.aestronglyMeasurable ?_
  have hf : MeasurePreserving Prod.fst (ν.prod ν) ν := measurePreserving_fst
  exact (hf.quasiMeasurePreserving.ae hb).mono fun z hz => hz z.2

theorem iid_interaction_eq (hK : Measurable (Function.uncurry K)) (hg : Integrable g ν)
    (hb : ∀ᵐ x ∂ν, ∀ y, |K x y| ≤ g x) (hN : 0 < N) :
    (∫ x : Fin N → X, meanInteraction K x ∂Measure.pi fun _ => ν) / N =
      populationInteraction ν K + (meanDiagonal ν K - populationInteraction ν K) / N := by
  let m := Measure.pi fun _ : Fin N => ν
  let A := populationInteraction ν K
  let D := meanDiagonal ν K
  have hi (i j : Fin N) : Integrable (fun x => K (x i) (x j)) m := by
    have he := measurePreserving_eval (fun _ : Fin N => ν) i
    have hm : Measurable (fun x : Fin N → X => K (x i) (x j)) :=
      hK.comp (show Measurable (fun x : Fin N → X => (x i,x j)) from
        (measurable_pi_apply i).prodMk (measurable_pi_apply j))
    exact (he.integrable_comp hg.aestronglyMeasurable).mpr hg |>.mono'
      hm.aestronglyMeasurable ((he.quasiMeasurePreserving.ae hb).mono fun x hx => hx (x j))
  have he (i j : Fin N) :
      (∫ x, K (x i) (x j) ∂m) = A + if i = j then D - A else 0 := by
    by_cases h : i = j
    · subst j
      rw [if_pos rfl,add_sub_cancel]
      have hp := measurePreserving_eval (fun _ : Fin N => ν) i
      have hm : Measurable (fun x => K x x) := hK.comp (measurable_id.prodMk measurable_id)
      exact (integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable).symm.trans
        (by rw [hp.map_eq]; rfl)
    · rw [if_neg h,add_zero]
      have hp := measurePreserving_pair ν (Ne.symm h)
      exact (integral_map hp.measurable.aemeasurable hK.aestronglyMeasurable).symm.trans
        (by rw [hp.map_eq]; rfl)
  unfold meanInteraction pairSum
  rw [integral_div,integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => hi i j)]
  have he' (i : Fin N) := integral_finset_sum univ (fun j _ => hi i j)
  simp only [he',he,sum_add_distrib,sum_ite_eq,mem_univ,if_true,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hn : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  dsimp [A,D]
  field_simp

end JabinWang
