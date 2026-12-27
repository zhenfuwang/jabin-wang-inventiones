import JabinWang.PeriodicCalculus
import JabinWang.ProductL1Dual

/-!
# The gradient operator on smooth periodic tests

Regard the gradient as an element of the finite sum of scalar L¹
spaces. Its norm is the total variation used in the dual estimate
for Definition 1.
-/

namespace JabinWang
open MeasureTheory Finset WithLp Filter
open scoped ContDiff ENNReal

variable {d : ℕ} {φ ψ : Cell d → ℝ}

def periodicTestSpace (d : ℕ) : Submodule ℝ (Cell d → ℝ) where
  carrier := {φ | PeriodicTest φ}
  zero_mem' := ⟨contDiff_const, fun _ _ => rfl⟩
  add_mem' h k := ⟨h.1.add k.1, fun b x => by simp only [Pi.add_apply, h.2 b x, k.2 b x]⟩
  smul_mem' a _ h := ⟨contDiff_const.smul h.1, fun b x => by simp only [Pi.smul_apply, h.2 b x]⟩

theorem PeriodicTest.memLp (h : PeriodicTest φ) (p : ℝ≥0∞) : MemLp φ p (torusVolume d) := by
  obtain ⟨C, hb⟩ := h.bounded
  exact MemLp.of_bound h.integrable.aestronglyMeasurable C (ae_of_all _ hb)

theorem PeriodicTest.partial_add (h : PeriodicTest φ) (k : PeriodicTest ψ) (j : Fin d) :
    cellPartial j (φ + ψ) = cellPartial j φ + cellPartial j ψ := by
  funext x
  rw [cellPartial, fderiv_add (h.1.differentiable (by simp) x) (k.1.differentiable (by simp) x)]
  rfl

theorem PeriodicTest.partial_smul (h : PeriodicTest φ) (a : ℝ) (j : Fin d) :
    cellPartial j (a • φ) = a • cellPartial j φ := by
  funext x
  rw [cellPartial, fderiv_const_smul (h.1.differentiable (by simp) x) a]
  rfl

noncomputable def testVariation (φ : Cell d → ℝ) :=
  ∑ j, ∫ x, ‖cellPartial j φ x‖ ∂torusVolume d

theorem testVariation_nonneg (φ : Cell d → ℝ) : 0 ≤ testVariation φ :=
  sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _

namespace periodicTestSpace

theorem test (φ : periodicTestSpace d) : PeriodicTest φ.val := φ.property

noncomputable def component (φ : periodicTestSpace d) (j : Fin d) :=
  (((test φ).partial j).memLp 1).toLp (cellPartial j φ.val)

theorem component_ae (φ : periodicTestSpace d) (j : Fin d) :
    component φ j =ᵐ[torusVolume d] cellPartial j φ.val :=
  (((test φ).partial j).memLp 1).coeFn_toLp

noncomputable def gradient (d : ℕ) : periodicTestSpace d →ₗ[ℝ] L1Vector d (torusVolume d) where
  toFun φ := toLp 1 (component φ)
  map_add' φ ψ := by
    apply (WithLp.linearEquiv 1 ℝ _).injective
    change component (φ + ψ) = component φ + component ψ
    funext j
    apply Lp.ext
    refine (component_ae _ _).trans ?_
    rw [Submodule.coe_add, (test φ).partial_add (test ψ)]
    exact ((component_ae _ _).add (component_ae _ _)).symm.trans (Lp.coeFn_add _ _).symm
  map_smul' a φ := by
    apply (WithLp.linearEquiv 1 ℝ _).injective
    change component (a • φ) = a • component φ
    funext j
    apply Lp.ext
    refine (component_ae _ _).trans ?_
    rw [Submodule.coe_smul, (test φ).partial_smul]
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
    filter_upwards [component_ae φ j] with x hx
    simp only [Pi.smul_apply, hx]

theorem gradient_norm (φ : periodicTestSpace d) :
    ‖gradient d φ‖ = testVariation φ.val := by
  rw [L1Vector.norm_sum, testVariation]
  refine sum_congr rfl fun j _ => ?_
  change ‖component φ j‖ = _
  rw [L1.norm_eq_integral_norm]
  exact integral_congr_ae ((component_ae φ j).mono fun _ hx => congrArg norm hx)

theorem gradient_two (φ : periodicTestSpace d) (j : Fin d) :
    MemLp (gradient d φ j) 2 (torusVolume d) :=
  (((test φ).partial j).memLp 2).ae_eq (component_ae φ j).symm

end periodicTestSpace
end JabinWang
