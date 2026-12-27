import JabinWang.SingularDivergence
import JabinWang.EnergyDissipation
import JabinWang.EnergyInteraction

/-!
# Absorbing the difference of two singular drifts with spatial dissipation
-/

namespace JabinWang
open MeasureTheory Filter Real Finset
open Set (Icc Ioc Ico Ioo)
open scoped ENNReal Topology RealInnerProductSpace ContDiff

namespace SingularFlow
open Inviscid

variable {d : ℕ} {ι : Type*} {A : CellAction d ι} {κ : KernelDistribution d}
  {s t T τ σ c b B C B' C' M L : ℝ}
  {r v : ℝ → Cell d → ℝ} {ψ : Cell d → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ}
  {p q : Cell d → ℝ} {P Q V W : Fin d → Cell d → ℝ}

open FlowEnergy
open RelativeFlow (distance distance_nonneg)

noncomputable def coefficient (κ : KernelDistribution d) (B C : ℝ) :=
  d * C * negativeNorm κ + B * negativeNorm (kernelDiv κ)

noncomputable def variation (P Q : Fin d → Cell d → ℝ) : ℝ :=
  ∑ j, distance (P j) (Q j)

theorem coefficient_nonneg (κ : KernelDistribution d) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    0 ≤ coefficient κ B C := add_nonneg
  (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC) (negativeNorm_nonneg _))
  (mul_nonneg hB (negativeNorm_nonneg _))

theorem variation_nonneg (P Q : Fin d → Cell d → ℝ) : 0 ≤ variation P Q :=
  sum_nonneg fun _ _ => distance_nonneg _ _

theorem distance_sq (hp : BoundedObservable p) (hq : BoundedObservable q) :
    distance p q ^ 2 ≤ squareGap (torusVolume d) p q := by
  have hi : Integrable (fun x => |(1:ℝ)| * |p x - q x| ^ 2) (torusVolume d) := by
    simp only [abs_one,one_mul,sq_abs]
    simp only [sq]
    exact ((hp.sub hq).mul (hp.sub hq)).integrable (torusVolume d)
  simpa [distance,squareGap] using weighted_square (integrable_const _) hi

theorem drift_difference (hp : Slice p P B C) (hq : Slice q Q B' C')
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (F : Cell d → E)
    (e : Fin d → E) (f : Cell d → ℝ) (x : Cell d) :
    |adv q Q (fun j y => velocity κ F e p j y - velocity κ F e q j y)
      (fun y => divergence κ f p y - divergence κ f q y) x| ≤
        coefficient κ B' C' * variation P Q := by
  have hs := variation_nonneg P Q
  have h₁ := negativeNorm_nonneg κ
  have h₂ := negativeNorm_nonneg (kernelDiv κ)
  have hD : |divergence κ f p x - divergence κ f q x| ≤
      negativeNorm (kernelDiv κ) * variation P Q := by
    rw [divergence,divergence,add_sub_add_left_eq_sub]
    exact hd.convolution_gap () hp.toTorusW11 hq.toTorusW11 x
  have hK (j) : |velocity κ F e p j x - velocity κ F e q j x| ≤
      negativeNorm κ * variation P Q := by
    rw [velocity,velocity,add_sub_add_left_eq_sub]
    exact hk.convolution_gap j hp.toTorusW11 hq.toTorusW11 x
  unfold adv coefficient
  rw [add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    have hu := sum_le_sum (s := univ) fun j _ =>
      mul_le_mul (hK j) (hq.bound j x) (abs_nonneg _) (mul_nonneg h₁ hs)
    simp only [abs_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hu ⊢
    exact hu.trans_eq (by ring)
  · rw [abs_mul,mul_assoc]
    exact mul_le_mul (hq.upper x) hD (abs_nonneg _) ((abs_nonneg _).trans (hq.upper x))

theorem interaction_bound (hp : Slice p P B C) (hq : Slice q Q B' C')
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (F : Cell d → E)
    (e : Fin d → E) (f : Cell d → ℝ) :
    -(∫ x, adv q Q (fun j y => velocity κ F e p j y - velocity κ F e q j y)
      (fun y => divergence κ f p y - divergence κ f q y) x * (p x - q x) ∂torusVolume d) ≤
      coefficient κ B' C' * variation P Q * distance p q := by
  refine (neg_le_abs _).trans ?_
  rw [← Real.norm_eq_abs,distance,← integral_const_mul]
  apply norm_integral_le_of_norm_le (((hp.sub hq).value.norm.integrable _).const_mul _)
  refine ae_of_all _ fun x => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (drift_difference hp hq hk hd F e f x) (abs_nonneg _)

theorem absorb {α : ℝ} (hα : 0 < α) (hp : Slice p P B C) (hq : Slice q Q B' C') (a : ℝ) :
    2 * (a * variation P Q * distance p q) ≤
      d * (a^2 / α) * squareGap (torusVolume d) p q + α * gradientGap P Q := by
  have he (j : Fin d) : 2 * (a * distance (P j) (Q j) * distance p q) ≤
      a^2 / α * squareGap (torusVolume d) p q +
        α * squareGap (torusVolume d) (P j) (Q j) := by
    have h₁ := mul_le_mul_of_nonneg_left (distance_sq hp.value hq.value) (sq_nonneg a)
    have h₂ := mul_le_mul_of_nonneg_left (distance_sq (hp.grad j) (hq.grad j)) (sq_nonneg α)
    field_simp
    linarith only [h₁,h₂,sq_nonneg (α * distance (P j) (Q j) - a * distance p q)]
  unfold variation gradientGap
  rw [Finset.mul_sum,Finset.sum_mul,Finset.mul_sum,Finset.mul_sum, mul_assoc (d:ℝ)]
  simpa only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s := univ) fun j _ => he j

end SingularFlow

end JabinWang
