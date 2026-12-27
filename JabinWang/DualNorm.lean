import JabinWang.TestAction
import JabinWang.DualFactorization
import JabinWang.SkewPotential

/-!
# Dual characterization and attainment in Definition 1

A test estimate in terms of the sum of the partial L¹ norms gives an
essentially bounded divergence potential at precisely the same cost.
Consequently the infimum in Definition 1 is attained, also for an
arbitrary family of scalar actions with a common bound.
-/

namespace JabinWang
open MeasureTheory Finset periodicTestSpace
open scoped ENNReal

variable {d : ℕ} {ι : Type*} {F : CellAction d ι} {C : ℝ}

theorem TestLinear.potentialSize (h : TestLinear F) (hC : 0 ≤ C)
    (hb : ∀ i φ, PeriodicTest φ → |F i φ| ≤ C * testVariation φ) :
    PotentialSize F C := by
  choose A hA using h
  have ha (i : ι) (φ : periodicTestSpace d) : |(-A i) φ| ≤ C * ‖gradient d φ‖ := by
    rw [LinearMap.neg_apply, abs_neg, hA, gradient_norm]
    exact hb i _ (test φ)
  choose G hg he using fun i => factor_through_bound (gradient d) (-A i) hC (ha i)
  choose V hv hV hrep using fun i => L1Vector.dual (G i)
  have hp : IsPotential F V := by
    intro i φ hφ
    let ψ : periodicTestSpace d := ⟨φ, hφ⟩
    have hh := hrep i (gradient d ψ) (gradient_two ψ)
    rw [he, LinearMap.neg_apply, hA] at hh
    apply neg_eq_iff_eq_neg.mp
    refine hh.trans (sum_congr rfl fun j _ => ?_)
    exact integral_congr_ae ((ae_eq_refl (V i j)).mul (component_ae ψ j))
  exact hp.size_of_ae hC (fun i j => (hv i j).1.aemeasurable)
    fun i j => (hV i j).mono fun _ hx => hx.trans (hg i)

theorem potentialSize_iff_test_bound :
    PotentialSize F C ↔ 0 ≤ C ∧ TestLinear F ∧
      ∀ i φ, PeriodicTest φ → |F i φ| ≤ C * testVariation φ := by
  refine ⟨fun h => ?_, fun h => h.2.1.potentialSize h.1 h.2.2⟩
  have hk : NegSobolev F := ⟨_, h⟩
  exact ⟨h.1, hk.testLinear, fun i φ hφ => (hk.test_bound i hφ).trans
    (mul_le_mul_of_nonneg_right h.norm_le (testVariation_nonneg φ))⟩

theorem NegSobolev.attained (h : NegSobolev F) : PotentialSize F (negativeNorm F) :=
  h.testLinear.potentialSize (negativeNorm_nonneg _) fun i _ hφ => h.test_bound i hφ

theorem NegSobolev.norm_le_iff (h : NegSobolev F) (hC : 0 ≤ C) :
    negativeNorm F ≤ C ↔ ∀ i φ, PeriodicTest φ → |F i φ| ≤ C * testVariation φ := by
  refine ⟨fun he i φ hφ => (h.test_bound i hφ).trans
    (mul_le_mul_of_nonneg_right he (testVariation_nonneg φ)), fun hb => ?_⟩
  exact (h.testLinear.potentialSize hC hb).norm_le

end JabinWang
