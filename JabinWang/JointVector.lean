import JabinWang.FisherL1
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Weak gradients in the Euclidean product norm
-/

namespace JabinWang
open MeasureTheory Set Filter Real
open scoped ENNReal Topology

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : ℝ}

section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} {u : Fin k → X → E}

/-- Collect the label derivatives with their Euclidean product norm. -/
noncomputable def jointVector (u : Fin k → X → E) (x : X) : PiLp 2 (fun _ : Fin k => E) :=
  WithLp.toLp 2 fun i => u i x

theorem jointVector_integrable (hu : ∀ i, Integrable (u i) μ) :
    Integrable (jointVector u) μ := by
  let A (i : Fin k) : E →L[ℝ] (Fin k → E) :=
    ContinuousLinearMap.pi fun j => if i = j then ContinuousLinearMap.id ℝ E else 0
  have h : Integrable (fun x i => u i x) μ := by
    have hsum : Integrable (fun x => ∑ i, A i (u i x)) μ :=
      integrable_finset_sum Finset.univ (fun i _ => (A i).integrable_comp (hu i))
    refine hsum.congr (ae_of_all _ fun x => ?_)
    funext j
    dsimp only
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [A]
    · intro i _ hi
      simp [A, hi]
    · simp
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => E)).symm.toContinuousLinearMap.integrable_comp
    h

theorem jointVector_data (h : ∀ i, DensityGradientData μ f (u i))
    (hf : Integrable f μ) (hn : ∀ᵐ x ∂μ, 0 ≤ f x) :
    DensityGradientData μ f (jointVector u) := by
  refine ⟨hn, hf, jointVector_integrable (fun i => (h i).gradient), ?_⟩
  filter_upwards [ae_all_iff.mpr (fun i => (h i).vacuum)] with x hx
  intro hz
  exact PiLp.ext fun i => hx i hz

omit [MeasurableSpace X] in
theorem jointVector_cost (u b : Fin k → X → E) (x : X) (a : ℝ) :
    fisherCost a (jointVector u x) (jointVector b x) =
      ∑ i, fisherCost a (u i x) (b i x) := by
  rw [fisherCost, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  rfl

omit [InnerProductSpace ℝ E] [MeasurableSpace X] in
theorem jointVector_bound (b : Fin k → X → E) (x : X) (hb : ∀ i, ‖b i x‖ ≤ L) :
    ‖jointVector b x‖ ≤ √k * L := by
  by_cases hk : k = 0
  · subst k
    simp [PiLp.norm_eq_of_L2]
  have hL := (norm_nonneg _).trans (hb ⟨0, Nat.pos_of_ne_zero hk⟩)
  rw [PiLp.norm_eq_of_L2]
  refine (Real.sqrt_le_sqrt (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hb i) 2)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hL]

end

end JabinWang
