import JabinWang.ParticleDual

/-!
# Sums under independent copies

For a nonempty product, integrability of the sum of identical one-site
observables is equivalent to one-site integrability. For the converse,
freeze the other coordinates at any good point given by Fubini.
-/

namespace JabinWang
open MeasureTheory Finset

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {N : ℕ} {g : X → ℝ}

theorem integrable_tensor_sum_iff (hN : 0 < N) :
    Integrable (fun x : Fin N → X => ∑ i, g (x i)) (Measure.pi fun _ => μ) ↔
      Integrable g μ := by
  refine ⟨?_, fun hg => integrable_finset_sum _ fun i _ =>
    (measurePreserving_eval (fun _ : Fin N => μ) i).integrable_comp_of_integrable hg⟩
  intro h
  cases N with
  | zero => exact False.elim (Nat.lt_irrefl 0 hN)
  | succ n =>
    let i : Fin (n + 1) := 0
    have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) i).symm
    have hi := (he.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr h
    obtain ⟨y, hy⟩ := hi.prod_left_ae.exists
    have hh : Integrable (fun x => g x + ∑ j, g (y j)) μ := by
      simpa only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.sum_univ_succAbove _ i,
        Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using hy
    exact (hh.sub (integrable_const (∑ j, g (y j)))).congr (ae_of_all _ fun x =>
      add_sub_cancel_right (g x) _)

theorem integral_tensor_sum (hg : Integrable g μ) (N : ℕ) :
    (∫ x : Fin N → X, ∑ i, g (x i) ∂Measure.pi fun _ => μ) = N * ∫ x, g x ∂μ := by
  have hi (i : Fin N) := (measurePreserving_eval (fun _ : Fin N => μ) i)
  have he (i : Fin N) : (∫ x, g (x i) ∂Measure.pi (fun _ : Fin N => μ)) = ∫ x, g x ∂μ := by
    have hmg : AEStronglyMeasurable g ((Measure.pi (fun _ : Fin N => μ)).map (Function.eval i)) :=
      (hi i).map_eq.symm ▸ hg.aestronglyMeasurable
    exact (integral_map (hi i).measurable.aemeasurable hmg).symm.trans
      (by rw [(hi i).map_eq])
  have hh (i : Fin N) (_ : i ∈ univ) :
      Integrable (fun x => g (x i)) (Measure.pi (fun _ : Fin N => μ)) :=
    (hi i).integrable_comp_of_integrable hg
  rw [integral_finset_sum _ hh]
  simp [he]

end JabinWang
