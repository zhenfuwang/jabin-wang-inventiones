import JabinWang.JointScorePrefix
import JabinWang.PrefixEquation
import JabinWang.FunctionKernel

/-!
# Interactions admitting a smooth joint potential
-/

namespace JabinWang

open MeasureTheory Set Finset InteractionFields
open scoped RealInnerProductSpace ENNReal ContDiff

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {F : Cell d → E} {κ : KernelDistribution d}
  {K : Fin d → Cell d → ℝ} {B T s σ : ℝ} {U : (Fin N → Cell d) → ℝ}
  {μ : Measure (ℝ × (Fin N → Cell d))}

/-- The empirical drift is the gradient of U on configuration space.
The kernel split records the action on the diagonal separately. -/
structure ReversibleInteraction (κ : KernelDistribution d) (K : Fin d → Cell d → ℝ)
    (U : (Fin N → Cell d) → ℝ) (B : ℝ) : Prop where
  split : KernelSplit κ 0 K B
  test : JointPeriodicTest U
  gradient : ∀ (i : Fin N) (j : Fin d) x,
    jointPartial i j U x = particleRow (K j) i (0,x)

/-- Squared Euclidean norm of the joint gradient. -/
noncomputable def forceSquare (U : (Fin N → Cell d) → ℝ) (x : Fin N → Cell d) : ℝ :=
  ∑ i, ∑ j, (jointPartial i j U x)^2

theorem forceSquare_nonneg (U : (Fin N → Cell d) → ℝ) (x) : 0 ≤ forceSquare U x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem forceSquare_test (hU : JointPeriodicTest U) : JointPeriodicTest (forceSquare U) := by
  refine joint_of_periodic (ContDiff.sum (fun i _ => ContDiff.sum (fun j _ =>
    (partial_joint hU i j).1.pow 2))) ?_
  intro a x
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    congrArg (fun r : ℝ => r^2) ((partial_joint hU i j).2.1 a x)

theorem static_configuration (hU : JointPeriodicTest U) :
    MovingConfiguration (fun z => U z.2) :=
  ⟨hU.1.comp contDiff_snd, fun _ => hU.2.1⟩

theorem configuration_partial (he : Orthonormal ℝ e) (U : (Fin N → Cell d) → ℝ)
    (i : Fin N) (j : Fin d) (z : ℝ × (Fin N → Cell d)) :
    ⟪(configurationTest e U).grad i z, e j⟫ = jointPartial i j U z.2 := by
  simp [configurationTest, sum_inner, real_inner_smul_left, orthonormal_iff_ite.mp he, jointPartial]

theorem forceSquare_integral [IsFiniteMeasure μ] (he : Orthonormal ℝ e) (hU : JointPeriodicTest U) :
    (∫ z, forceSquare U z.2 ∂μ) = scoreEnergy μ (configurationTest e U).grad := by
  have hi (i : Fin N) (_ : i ∈ Finset.univ) :
      Integrable (fun z => ∑ j, (jointPartial i j U z.2)^2) μ := by
    apply integrable_finset_sum
    intro j _
    have ht := partial_joint hU i j
    have hh : JointPeriodicTest (fun x => (jointPartial i j U x)^2) :=
      joint_of_periodic (ht.1.pow _) (fun a x => congrArg (fun r : ℝ => r^2) (ht.2.1 a x))
    exact (joint_memLp_top hh).integrable le_top
  unfold forceSquare scoreEnergy
  rw [integral_finset_sum _ hi]
  refine sum_congr rfl fun i _ => integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [← real_inner_self_eq_norm_sq]
  conv_rhs =>
    rhs
    change ∑ j, jointPartial i j U z.2 • e j
  simp only [inner_sum, real_inner_smul_right, configuration_partial he, sq]

theorem ReversibleInteraction.field (h : ReversibleInteraction κ K U B) (e : Fin d → E) :
    (configurationTest e U).grad = empiricalPotential e (kernelFields 0 K 0 0) := by
  funext i z
  change (∑ j, jointPartial i j U z.2 • e j) = ∑ j, particleRow (K j) i z • e j
  simp only [h.gradient]
  rfl

end JabinWang
