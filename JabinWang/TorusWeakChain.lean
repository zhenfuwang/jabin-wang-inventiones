import JabinWang.ScoreExponential

/-!
# Weak logarithm and reciprocal on an essential interval
-/

namespace JabinWang

open MeasureTheory Filter Set Finset FirstOrder Inviscid
open scoped ENNReal NNReal Topology ContDiff

variable {d n : ℕ} {j : Fin d} {u v f g : Cell d → ℝ}
  {s b : Fin d → Cell d → ℝ} {H : Fin d → Fin d → Cell d → ℝ}
  {r : ℝ → Cell d → ℝ} {p t T M B C R G L c : ℝ}

theorem TorusW11.chain_interval {φ a : ℝ → ℝ} (hw : TorusW11 u s)
    (hC : 0 ≤ C) (hs : ∀ j, ∀ᵐ x ∂volume, |s j x| ≤ C)
    (hr : ∀ᵐ x ∂volume, u x ∈ Icc c B)
    (ha : ContinuousOn a (Icc c B))
    (hd : ∀ x ∈ Icc c B, HasDerivAt φ (a x) x) :
    TorusW11 (fun x => φ (u x)) (fun j x => a (u x) * s j x) := by
  obtain ⟨v,hv,he⟩ := weak_lipschitz hw hC hs
  obtain ⟨K,hK⟩ := hv.2
  have hpre : IsClosed (v ⁻¹' (Icc c B)) := isClosed_Icc.preimage hK.continuous
  have heq : v ⁻¹' (Icc c B) =ᵐ[volume] univ := by
    filter_upwards [he,hr] with x hx hy
    exact propext (iff_true_intro (show v x ∈ Icc c B by rwa [hx]))
  have hv' (x) : v x ∈ Icc c B := by
    change x ∈ v ⁻¹' (Icc c B)
    rw [hpre.ae_eq_univ_iff_eq.mp heq]
    exact mem_univ _
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  have hl : LipschitzOnWith R.toNNReal φ (Icc c B) :=
    (convex_Icc c B).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (f' := a) (fun x hx => (hd x hx).hasDerivWithinAt)
      (fun x hx => NNReal.coe_le_coe.mp ((hR x hx).trans (Real.le_coe_toNNReal _)))
  refine weak_chain_lipschitz hw hv he ?_ (fun _ => hd _ (hv' _))
  refine ⟨fun m x => congrArg φ (hv.1 m x),R.toNNReal * K,LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  rw [NNReal.coe_mul,mul_assoc]
  exact (hl.dist_le_mul _ (hv' x) _ (hv' y)).trans
    (mul_le_mul_of_nonneg_left (hK.dist_le_mul x y) (NNReal.coe_nonneg _))

theorem TorusW11.logarithm (hw : TorusW11 u s) (hC : 0 ≤ C)
    (hs : ∀ j, ∀ᵐ x ∂volume, |s j x| ≤ C)
    (hc : 0 < c) (hr : ∀ᵐ x ∂volume, u x ∈ Icc c B) :
    TorusW11 (fun x => Real.log (u x)) (fun j x => (u x)⁻¹ * s j x) :=
  hw.chain_interval (a := fun x => x⁻¹) hC hs hr
    (continuousOn_id.inv₀ fun _ hx => (hc.trans_le hx.1).ne')
    (fun _ hx => Real.hasDerivAt_log (hc.trans_le hx.1).ne')

theorem TorusW11.reciprocal (hw : TorusW11 u s) (hC : 0 ≤ C)
    (hs : ∀ j, ∀ᵐ x ∂volume, |s j x| ≤ C)
    (hc : 0 < c) (hr : ∀ᵐ x ∂volume, u x ∈ Icc c B) :
    TorusW11 (fun x => (u x)⁻¹) (fun j x => -((u x)^2)⁻¹ * s j x) :=
  hw.chain_interval (a := fun x => -(x ^ 2)⁻¹) hC hs hr
    (((continuousOn_id.pow 2).inv₀ fun _ hx =>
      pow_ne_zero _ (hc.trans_le hx.1).ne').neg)
    (fun _ hx => hasDerivAt_inv (hc.trans_le hx.1).ne')
end JabinWang
