import JabinWang.TestGradient
import JabinWang.NegativeSobolev
import JabinWang.PeriodicParts

/-!
# Linear actions on periodic test functions

Only the restriction to smooth periodic tests needs to be linear.
Both integration against an integrable function and divergence of a
bounded vector field define such actions.
-/

namespace JabinWang
open MeasureTheory Finset periodicTestSpace
open scoped ENNReal

variable {d : ℕ} {ι : Type*} {F : CellAction d ι}

/-- Linearity is required only on the test space. -/
def TestLinear (F : CellAction d ι) : Prop :=
  ∀ i, ∃ A : periodicTestSpace d →ₗ[ℝ] ℝ, ∀ φ : periodicTestSpace d, A φ = F i φ.val

theorem testLinear_of_integrable {k : ι → Cell d → ℝ}
    (hk : ∀ i, Integrable (k i) (torusVolume d)) :
    TestLinear (fun i φ => ∫ x, k i x * φ x ∂torusVolume d) := by
  intro i
  refine ⟨{ toFun := fun φ => ∫ x, k i x * φ.val x ∂torusVolume d
            map_add' := ?_
            map_smul' := ?_ }, fun _ => rfl⟩
  · intro φ ψ
    simp only [Submodule.coe_add, Pi.add_apply, mul_add]
    exact integral_add ((test φ).integrable_mul_right (hk i)) ((test ψ).integrable_mul_right (hk i))
  · intro a φ
    simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => mul_left_comm _ _ _)

theorem NegSobolev.testLinear (h : NegSobolev F) : TestLinear F := by
  obtain ⟨B, _, V, hV, hb⟩ := h
  intro i
  have hi (j : Fin d) : Integrable (V i j) (torusVolume d) :=
    Integrable.of_bound (hb i j).1.aestronglyMeasurable B (hb i j).2.2
  have he (φ : periodicTestSpace d) := hV i φ.val (test φ)
  refine ⟨{ toFun := fun φ => F i φ.val
            map_add' := ?_
            map_smul' := ?_ }, fun _ => rfl⟩
  · intro φ ψ
    rw [he, he, he, ← neg_add, ← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [Submodule.coe_add, (test φ).partial_add (test ψ)]
    simp only [Pi.add_apply, mul_add]
    exact integral_add (((test φ).partial j).integrable_mul_right (hi j))
      (((test ψ).partial j).integrable_mul_right (hi j))
  · intro a φ
    rw [he, he, RingHom.id_apply, smul_eq_mul, mul_neg, mul_sum]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [Submodule.coe_smul, (test φ).partial_smul, ← integral_const_mul]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact integral_congr_ae (ae_of_all _ fun x => mul_left_comm _ _ _)

end JabinWang
