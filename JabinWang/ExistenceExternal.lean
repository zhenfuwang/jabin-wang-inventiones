import JabinWang.ExistenceSystem
import JabinWang.ExistenceSiteForm

/-!
# External divergence after freezing all other particles
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {N d : ℕ} {T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace System
variable (L : System d E)

noncomputable def advection (φ : Config N d → ℝ) (i : Fin N) (x : Config N d) :=
  ∑ a, siteForm (L.multiplier a) i (jointPartial i a φ) x

noncomputable def external (φ : Config N d → ℝ) (i : Fin N) (x : Config N d) :=
  L.advection φ i x + φ x * L.f (x i)

theorem advection_integrable {φ : Config N d → ℝ} (h : JointPeriodicTest φ) (i : Fin N) :
    Integrable (L.advection φ i) (base N d) :=
  integrable_finset_sum _ fun a _ => siteForm_integrable (L.multiplier a) i (partial_joint h i a)

theorem advection_formula {φ : Config N d → ℝ} (h : JointPeriodicTest φ) (i : Fin N) :
    Integrable (fun x => ∑ a, jointPartial i a φ x * ⟪L.F (x i), L.e a⟫) (base N d) ∧
    (∫ x, L.advection φ i x ∂base N d) =
      ∫ x, ∑ a, jointPartial i a φ x * ⟪L.F (x i), L.e a⟫ ∂base N d := by
  have hi (a) (_ : a ∈ Finset.univ) :
      Integrable (fun x => jointPartial i a φ x * ⟪L.F (x i), L.e a⟫) (base N d) :=
    ((measurePreserving_eval (fun _ : Fin N => torusVolume d) i).integrable_comp_of_integrable
      (L.multiplier a).integrable).bdd_mul (partial_joint h i a).1.continuous.aestronglyMeasurable
        (partial_joint h i a).2.2
  refine ⟨integrable_finset_sum _ hi,?_⟩
  unfold advection
  rw [integral_finset_sum _ fun a _ => siteForm_integrable (L.multiplier a) i (partial_joint h i a),
    integral_finset_sum _ hi]
  exact Finset.sum_congr rfl fun a _ => siteForm_integral (L.multiplier a) i (partial_joint h i a)

theorem source_integrable {φ : Config N d → ℝ} (h : JointPeriodicTest φ) (i : Fin N) :
    Integrable (fun x => φ x * L.f (x i)) (base N d) :=
  (spatial_integrable h).mul_of_top_left (L.divergence.div_mem.comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin N => torusVolume d) i))

theorem external_integrable {φ : Config N d → ℝ} (h : JointPeriodicTest φ) (i : Fin N) :
    Integrable (L.external φ i) (base N d) :=
  (L.advection_integrable h i).add (L.source_integrable h i)

theorem external_zero {φ : Config N d → ℝ} (h : JointPeriodicTest φ) (i : Fin N) :
    (∫ x, L.external φ i x ∂base N d) = 0 := by
  unfold external
  rw [integral_add (L.advection_integrable h i) (L.source_integrable h i), add_eq_zero_iff_eq_neg,
    ← integral_neg]
  rw [(L.advection_formula h i).2]
  apply integral_eq_of_update (torusVolume d) i (L.advection_formula h i).1
    (L.source_integrable h i).neg
  intro x
  have he := (L.divergence.divergence _ (joint_update h x i)).2
  simp only [Pi.neg_apply, integral_neg]
  simp only [joint_update_partial h] at he
  simp only [Function.update_self]
  simpa only [neg_neg, mul_comm] using (congrArg Neg.neg he).symm

end System

end JabinWang.Existence
