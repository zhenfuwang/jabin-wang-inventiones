import Mathlib.Analysis.NormedSpace.HahnBanach.Extension

/-!
# Extending a linear functional controlled by a linear map

The estimate makes the induced functional well defined on the range,
even when the controlling map has a nontrivial kernel. The real
Hahn–Banach theorem gives an extension with the same bound.
-/

namespace JabinWang

theorem factor_through_bound {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (D : E →ₗ[ℝ] F) (A : E →ₗ[ℝ] ℝ)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, |A x| ≤ C * ‖D x‖) :
    ∃ G : F →L[ℝ] ℝ, ‖G‖ ≤ C ∧ ∀ x, G (D x) = A x := by
  have he (x y : E) (hxy : D x = D y) : A x = A y := by
    simpa only [map_sub, hxy, sub_self, norm_zero, mul_zero, abs_nonpos_iff,
      sub_eq_zero] using h (x - y)
  choose u hu using fun z : LinearMap.range D => z.property
  let B : LinearMap.range D →ₗ[ℝ] ℝ :=
    { toFun := fun z => A (u z)
      map_add' := fun x y => by
        rw [← map_add]
        exact he _ _ (by rw [hu, map_add, hu, hu]; rfl)
      map_smul' := fun c x => by
        change A (u (c • x)) = c • A (u x)
        rw [← map_smul]
        exact he _ _ (by rw [hu, map_smul, hu]; rfl) }
  have hb (z : LinearMap.range D) : ‖B z‖ ≤ C * ‖z‖ := by
    change ‖A (u z)‖ ≤ _
    rw [Real.norm_eq_abs]
    exact (h _).trans_eq (by rw [hu]; rfl)
  obtain ⟨G, hG, hn⟩ := Real.exists_extension_norm_eq _ (B.mkContinuous C hb)
  refine ⟨G, hn.trans_le (B.mkContinuous_norm_le hC hb), fun x => ?_⟩
  exact (hG ⟨D x, x, rfl⟩).trans (he _ x (hu _))

end JabinWang
