import Checks.RepulsionFamily
import JabinWang.ExchangeablePair
import JabinWang.VariationDeficit

/-!
# Detecting the generated correlation on any set of observed labels
-/

namespace JabinWang
namespace Checks.Repulsion

open MeasureTheory Set Finset Real RepulsivePotential
open scoped ENNReal RealInnerProductSpace ContDiff

variable {N d : ℕ} {σ T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E}

variable {p : (Fin N → Cell d) → ℝ} {k : ℕ} {j : Fin d} {e : Fin d → E}

private theorem pair_mean (hm : (∫ x, p x ∂base N d) = 1) (j : Fin d) :
    mean p (potential j) =
      (∫ x, p x * scaledPairSum N (fun z => repulsiveCosine j (z.1 - z.2)) x ∂base N d) -
        (-1) := by
  have hi := integrable_of_integral_eq_one hm
  have hj := (JointPeriodicTest.observable ((repulsive_pair j).energy_test N)).weighted hi
  simp only [mean,potential,mul_add,mul_one]
  rw [integral_add hj hi,hm,sub_neg_eq_add]
  rfl

theorem projection (hex : ExchangeableDensity (torusVolume d) p)
    (hm : (∫ x, p x ∂base N d) = 1) (hN : 1 < N) (hk : 0 < k) (b : Fin k ↪ Fin N)
    (j : Fin d) :
    mean (marginalDensity (torusVolume d) b p) (potential j) =
      ((k:ℝ)-1) / ((N:ℝ)-1) * mean p (potential j) := by
  have hg : BoundedObservable (fun z : Cell d × Cell d => repulsiveCosine j (z.1-z.2)) :=
    ⟨(repulsive_pair j).test.1.continuous.measurable.comp (measurable_fst.sub measurable_snd),
      1, fun z => by simp only [repulsiveCosine, Pi.neg_apply, abs_neg]; exact abs_cos_le_one _⟩
  rw [pair_mean (marginalDensity_mass b hm), pair_mean hm]
  exact hex.scaled_pair_marginal hm hg (by simp [repulsiveCosine,cosinePotential]) hN hk b

theorem distance_lower (hN : 0 < N) (hp : ∀ᵐ x ∂base N d, 0 ≤ p x)
    (hm : (∫ x, p x ∂base N d) = 1) (hd : 0 ≤ mean p (potential j)) :
    ENNReal.ofReal ((mean p (potential j))^2 / 4) ≤
      eLpNorm (p - productDensity N (fun _ => 1)) 1 (base N d) := by
  have ht := potential_test (N := N) j
  have hu : JointPeriodicTest (fun x => 1 - potential j x) :=
    joint_of_periodic (contDiff_const.sub ht.1) fun b x => by rw [ht.2.1 b x]
  have hi := integrable_of_integral_eq_one hm
  have hj := JointPeriodicTest.observable hu
  have h₀ : (∫ x, 1 - potential j x ∂base N d) = 1 := by
    rw [integral_sub (integrable_const _) ((JointPeriodicTest.observable ht).integrable _),
      centered hN j, sub_zero]
    simp
  have h₁ : (∫ x, p x * (1 - potential j x) ∂base N d) = 1 - mean p (potential j) := by
    simp only [mul_sub,mul_one]
    rw [integral_sub hi ((JointPeriodicTest.observable ht).weighted hi), hm]
    rfl
  have hh := variation_deficit_sq hp hm (ae_of_all _ fun x => sub_nonneg.mpr (ceiling j x))
    (hj.integrable _) ((hj.pow 2).integrable _) (hj.weighted hi) (by norm_num : (0:ℝ) < 4)
    (second hN j) (h₁.le.trans ((sub_le_self _ hd).trans_eq h₀.symm))
  rw [h₀,h₁,sub_sub_cancel] at hh
  rw [show productDensity N (fun _ : Cell d => (1:ℝ)) = fun _ => 1 by
    funext x; simp [productDensity]]
  exact hh

end Checks.Repulsion

end JabinWang
