import JabinWang.ReversibleEvolution
import JabinWang.EntropyDeficit
import JabinWang.TensorMoment
import JabinWang.MarginalGradient

/-!
# A centered interaction potential with a nondegenerate mean squared force
-/

namespace JabinWang

open MeasureTheory Set InteractionFields
open scoped RealInnerProductSpace ENNReal ContDiff

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {F : Cell d → E} {κ : KernelDistribution d}
  {K : Fin d → Cell d → ℝ} {B T s σ : ℝ} {U : (Fin N → Cell d) → ℝ}
  {μ : Measure (ℝ × (Fin N → Cell d))}

variable {r a L V : ℝ} {p : (Fin N → Cell d) → ℝ}

/-- Quantitative hypotheses on a potential on configuration space.
The reference measure in the moment estimates is the uniform product.
The drift is ∇U and the Laplacian eigenvalue is -r. -/
structure RepulsivePotential (κ : KernelDistribution d) (K : Fin d → Cell d → ℝ)
    (U : (Fin N → Cell d) → ℝ) (B r a L V : ℝ) : Prop extends ReversibleInteraction κ K U B where
  rate : 0 < r
  strength : 0 < a
  bound : 0 < L
  moment : 0 < V
  centered : (∫ x, U x ∂Measure.pi fun _ => torusVolume d) = 0
  laplacian : ∀ x, jointLaplacian U x = -r * U x
  ceiling : ∀ x, U x ≤ 1
  second : (∫ x, (1 - U x)^2 ∂Measure.pi fun _ => torusVolume d) ≤ V
  force_mean : a ≤ ∫ x, forceSquare U x ∂Measure.pi fun _ => torusVolume d
  force_bound : ∀ x, forceSquare U x ≤ L * (1 - U x)

namespace RepulsivePotential

noncomputable abbrev base (N d : ℕ) := Measure.pi (fun _ : Fin N => torusVolume d)

noncomputable def mean (p U : (Fin N → Cell d) → ℝ) := ∫ x, p x * U x ∂base N d

variable (h : RepulsivePotential κ K U B r a L V)
include h

theorem potential_observable : BoundedObservable (fun x => 1 - U x) := by
  have ht : JointPeriodicTest (fun x => 1 - U x) :=
    joint_of_periodic (contDiff_const.sub h.test.1) fun b x => by rw [h.test.2.1 b x]
  exact JointPeriodicTest.observable ht

theorem force_observable : BoundedObservable (forceSquare U) :=
  JointPeriodicTest.observable (forceSquare_test h.test)

theorem force_second : (∫ x, (forceSquare U x)^2 ∂base N d) ≤ L^2 * V := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.second (sq_nonneg L))
  rw [← integral_const_mul]
  refine integral_mono ((h.force_observable.pow 2).integrable _)
    (((h.potential_observable.pow 2).integrable _).const_mul _) fun x => ?_
  simpa only [mul_pow] using pow_le_pow_left₀ (forceSquare_nonneg U x) (h.force_bound x) 2

theorem mean_deficit (hm : ∫ x, p x ∂base N d = 1) :
    mean p (fun x => 1 - U x) = 1 - mean p U := by
  have hp := integrable_of_integral_eq_one hm
  unfold mean
  simp only [mul_sub, mul_one]
  rw [integral_sub hp (JointPeriodicTest.observable h.test |>.weighted hp),hm]

theorem square_le (hp : FiniteEntropyDensity (base N d) p) (hm : 0 ≤ mean p U) :
    (mean p U)^2 ≤ 4 * V * logPairing (base N d) p p := by
  have hi := integrable_of_integral_eq_one hp.mass
  have hu : (∫ x, 1 - U x ∂base N d) = 1 := by
    rw [integral_sub (integrable_const _) ((JointPeriodicTest.observable h.test).integrable _),
      h.centered,sub_zero]
    simp
  have hk : (∫ x, p x * (1 - U x) ∂base N d) = 1 - mean p U := h.mean_deficit hp.mass
  have hd := hk.le.trans ((sub_le_self _ hm).trans_eq hu.symm)
  have hb := entropy_deficit_sq hp.nonneg hp.mass hp.finite
    (ae_of_all _ fun x => sub_nonneg.mpr (h.ceiling x)) (h.potential_observable.integrable _)
    ((h.potential_observable.pow 2).integrable _) (h.potential_observable.weighted hi)
    h.moment h.second hd
  rwa [hu, hk, sub_sub_cancel] at hb

theorem force_upper (hp : FiniteEntropyDensity (base N d) p) :
    mean p (forceSquare U) ≤ L * (1 - mean p U) := by
  have hi := integrable_of_integral_eq_one hp.mass
  rw [← h.mean_deficit hp.mass, mean, mean, ← integral_const_mul]
  refine integral_mono_ae (h.force_observable.weighted hi)
    ((h.potential_observable.weighted hi).const_mul _) ?_
  filter_upwards [hp.nonneg] with x hx
  rw [mul_left_comm L]
  exact mul_le_mul_of_nonneg_left (h.force_bound x) hx

theorem force_lower (hp : FiniteEntropyDensity (base N d) p) :
    a/2 - (2 * L^2 * V / a) * logPairing (base N d) p p ≤ mean p (forceSquare U) := by
  have hi := integrable_of_integral_eq_one hp.mass
  have ha := h.strength
  have hl := h.bound
  have hv := h.moment
  let b := a / (2 * L^2 * V)
  have hb : 0 < b := by unfold b; positivity
  have hh := entropy_deficit hp.nonneg hp.mass hp.finite
    (ae_of_all _ (forceSquare_nonneg U)) (h.force_observable.integrable _)
    ((h.force_observable.pow 2).integrable _) (h.force_observable.weighted hi) hb.le
  have he : b * (a - mean p (forceSquare U)) ≤
      logPairing (base N d) p p + b^2 * (L^2 * V) :=
    (mul_le_mul_of_nonneg_left (sub_le_sub h.force_mean le_rfl) hb.le).trans
      (hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h.force_second (sq_nonneg _))))
  have hs : b^2 * (L^2 * V) = b * (a/2) := by
    unfold b
    field_simp
  have hj : b * (2 * L^2 * V / a) = 1 := by
    unfold b
    field_simp
  apply (mul_le_mul_iff_right₀ hb).mp
  rw [mul_sub, ← mul_assoc, hj, one_mul]
  linarith only [he,hs]

end RepulsivePotential

end JabinWang
