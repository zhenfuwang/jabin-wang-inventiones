import JabinWang.RegularizedField

/-!
# Tangential external velocities under a weakly differentiable law
-/

namespace JabinWang

open MeasureTheory Set Existence Filter
open scoped ENNReal RealInnerProductSpace Topology

variable {N d : ℕ} {κ τ : KernelDistribution d} {ρ : ℝ → Config N d → ℝ}
  {p : Config N d → ℝ} {T s σ : ℝ} {φ : SpaceTime N d → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f : Cell d → ℝ} {e : Fin d → E} {w : Fin N → SpaceTime N d → E}

/-- A component can either vanish almost everywhere or point along
a direction in which the configuration density has zero weak derivative. -/
def TangentField (F : Cell d → E) (e : Fin d → E) (p : Config N d → ℝ) : Prop :=
  ∀ j, fieldComponent F e j =ᵐ[torusVolume d] 0 ∨ ∀ i, PeriodicFlow.FlatDirection p i j

theorem TangentField.regularized (h : TangentField F e p) (hF : BoundedDivergence F f e)
    (n : ℕ) (j : Fin d) :
    regularizedField F e n j = 0 ∨ ∀ i, PeriodicFlow.FlatDirection p i j := by
  refine (h j).imp_left (fun hz => ?_)
  funext x
  rw [regularizedField, smoothSeq_eq_torus (hF.component_integrable j) (hF.component_periodic j)]
  exact (integral_congr_ae (hz.mul (ae_eq_refl
    (fun y => torusMollifier d n (y-x))))).trans (by simp)

theorem PeriodicTest.at_label {ψ : Cell d → ℝ} (h : PeriodicTest ψ) (i : Fin N) :
    JointPeriodicTest (fun y : Config N d => ψ (y i)) :=
  joint_of_periodic (h.1.comp (contDiff_apply ℝ (Cell d) i)) (fun a x => h.2 (a i) (x i))

theorem PeriodicTest.partial_at_label {ψ : Cell d → ℝ} (h : PeriodicTest ψ)
    (i : Fin N) (j : Fin d) (x : Config N d) :
    jointPartial i j (fun y : Config N d => ψ (y i)) x = cellPartial j ψ (x i) := by
  have he := joint_update_partial (h.at_label i) x i j (x i)
  simpa only [Function.update_eq_self,Function.update_self] using he.symm

theorem TangentField.transfer (h : TangentField F e p) (hF : BoundedDivergence F f e)
    (hi : Integrable p (base N d)) {g : Config N d → ℝ} (hg : JointPeriodicTest g)
    (i : Fin N) (n : ℕ) (j : Fin d) :
    let u := regularizedField F e n j
    (∫ x, p x * (jointPartial i j g x * u (x i)) ∂base N d) =
      -(∫ x, p x * (g x * cellPartial j u (x i)) ∂base N d) := by
  intro u
  rcases h.regularized hF n j with hz | ha
  · simp [u,hz,cellPartial]
  have ht := hF.regularized_test n j
  simpa only [ht.partial_at_label] using (ha i).parts hi hg (ht.at_label i)

theorem TangentField.parts (h : TangentField F e p) (hF : BoundedDivergence F f e)
    (hi : Integrable p (base N d)) {g : Config N d → ℝ} (hg : JointPeriodicTest g)
    (i : Fin N) (n : ℕ) :
    (∑ j, ∫ x, p x * (jointPartial i j g x * regularizedField F e n j (x i)) ∂base N d) =
      -(∫ x, p x * (g x * smoothSeq volume f n (x i)) ∂base N d) := by
  have hv (j : Fin d) (_ : j ∈ Finset.univ) :=
    (hg.mul (((hF.regularized_test n j).partial j).at_label i)).weighted hi
  simp only [h.transfer hF hi hg i n, Finset.sum_neg_distrib]
  rw [← integral_finset_sum _ hv, ← hF.regularized_divergence]
  simp only [← Finset.mul_sum, classicalDivergence]

end JabinWang
