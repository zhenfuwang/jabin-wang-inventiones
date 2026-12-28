import JabinWang.ScoreMeanBound

/-!
# Exponentiation of a periodic function with bounded weak derivatives
-/

namespace JabinWang

open MeasureTheory Set Filter Finset Morrey FirstOrder
open scoped ENNReal NNReal Topology

namespace Inviscid

noncomputable section

variable {d n k : ℕ} {p v b : Cell d → ℝ} {s : Fin d → Cell d → ℝ} {M G c B ε : ℝ}

theorem CellLipschitz.exp (hp : CellLipschitz p) :
    CellLipschitz (fun x => Real.exp (p x)) := by
  obtain ⟨R,hR⟩ := hp.bounded
  let L := (Real.exp R).toNNReal
  have he : LipschitzOnWith L Real.exp (Iic R) :=
    (convex_Iic R).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) (fun x hx => by
        apply NNReal.coe_le_coe.mp
        rw [coe_nnnorm,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
        exact (Real.exp_le_exp.mpr hx).trans (Real.le_coe_toNNReal _))
  obtain ⟨ht,C,hC⟩ := hp
  have h (x) : p x ∈ Iic R := (Real.le_norm_self _).trans (hR x)
  refine ⟨fun a x => congrArg Real.exp (ht a x), L * C,LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  rw [NNReal.coe_mul,mul_assoc]
  exact (he.dist_le_mul _ (h x) _ (h y)).trans
    (mul_le_mul_of_nonneg_left (hC.dist_le_mul x y) L.coe_nonneg)

theorem weak_lipschitz (hw : TorusW11 p s) (hM : 0 ≤ M)
    (hs : ∀ j, ∀ᵐ x ∂volume, |s j x| ≤ M) :
    ∃ u, CellLipschitz u ∧ u =ᵐ[volume] p := by
  obtain ⟨u,he,hu⟩ := exists_lipschitz_of_weak_bound hM hw.locally_integrable
    hw.cover_partial hs
  have ht : LipschitzWith ⟨d * M,mul_nonneg (Nat.cast_nonneg _) hM⟩ u :=
    LipschitzWith.of_dist_le_mul hu
  refine ⟨u,⟨?_,_,ht⟩,he⟩
  intro a
  let z : Cell d := fun j => (a j : ℝ)
  have h : (fun x => u (x + z)) = u := by
    refine Measure.eq_of_ae_eq (μ := volume) ?_
      (ht.continuous.comp (continuous_id.add continuous_const)) ht.continuous
    filter_upwards [(measurePreserving_add_right volume z).quasiMeasurePreserving.ae he,he]
      with x hx hy
    exact hx.trans ((hw.periodic a x).trans hy.symm)
  exact congrFun h

theorem weak_chain_lipschitz {u : Cell d → ℝ} {φ a : ℝ → ℝ} (hw : TorusW11 p s)
    (hu : CellLipschitz u) (he : u =ᵐ[volume] p)
    (hφ : CellLipschitz (fun x => φ (u x)))
    (ha : ∀ x, HasDerivAt φ (a (u x)) (u x)) :
    TorusW11 (fun x => φ (p x)) (fun j x => a (p x) * s j x) := by
  have ht (j) := (hu.w11.cover_partial j).unique_ae
    ((hw.cover_partial j).congr he (ae_eq_refl _)) hu.w11.locally_integrable
    (hu.w11.local_grad j) (hw.local_grad j)
  have hd : ∀ᵐ x ∂volume, DifferentiableAt ℝ u x :=
    (Classical.choose_spec hu.2).ae_differentiableAt
  refine hφ.w11.congr_ae (he.fun_comp φ)
    (fun a x => congrArg φ (hw.periodic a x)) ?_
    (fun j b x => congrArg₂ (· * ·) (congrArg a (hw.periodic b x)) (hw.periodic_grad j b x))
  intro j
  filter_upwards [he,ht j,hd] with x hx hj hd'
  have hdφ := (ha x).comp_hasFDerivAt x hd'.hasFDerivAt
  rw [cellPartial,show fderiv ℝ (fun y => φ (u y)) x = _ from hdφ.fderiv,
    ContinuousLinearMap.smul_apply,smul_eq_mul,hx,← hj,cellPartial]

theorem exp_weak_product (hw : TorusW11 p s) (hM : 0 ≤ M) (hs : ∀ j x, |s j x| ≤ M) :
    TorusW11 (fun x => Real.exp (p x)) (fun j x => Real.exp (p x) * s j x) := by
  obtain ⟨u,hu,he⟩ := weak_lipschitz hw hM (fun j => ae_of_all _ (hs j))
  exact weak_chain_lipschitz hw hu he hu.exp (fun _ => Real.hasDerivAt_exp _)

end
end Inviscid
end JabinWang
