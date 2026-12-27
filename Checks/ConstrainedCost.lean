import Checks.ConstrainedDensity
import JabinWang.ParticleKL

/-!
# Relative entropy and proper marginals under a parity constraint
-/

namespace JabinWang.Checks.Parity
open MeasureTheory Real Set Filter
open scoped ENNReal Topology RealInnerProductSpace

variable {N k : ℕ} {r : Cell 2 → ℝ} {T t : ℝ}

theorem relative_cost (hp : ∀ x, 0 < r x) (hr : Integrable r (torusVolume 2))
    (hm : ∫ x, r x ∂torusVolume 2 = 1) (hs : ∫ x, spin x * r x ∂torusVolume 2 = 0)
    (hN : 0 < N) :
    particleKL (torusVolume 2) (constrained r N) r = ENNReal.ofReal (log 2 / N) := by
  have ha := constrained_mass hr hm hs hN
  have hi : Integrable (constrained r N) (Measure.pi fun _ => torusVolume 2) := by
    by_contra hn
    exact (ha.trans_ne one_ne_zero) (integral_undef hn)
  have he (x : Fin N → Cell 2) :
      constrained r N x * log (constrained r N x / productDensity N r x) =
        constrained r N x * log 2 := by
    have hz : 0 < productDensity N r x := Finset.prod_pos fun i _ => hp (x i)
    rcases alternatives x with h|h <;> simp [constrained, h, hz.ne']
  have hf := particleKL_formula hN (constrained_nonneg hp _) ha (ae_of_all _ hp) hm
  have ht : particleKL (torusVolume 2) (constrained r N) r ≠ ∞ := by
    rw [hf.1]
    simp_rw [he]
    exact hi.mul_const _
  rw [← ENNReal.ofReal_toReal ht, hf.2, particleEntropy, normalizedRelativeEntropy]
  simp_rw [he]
  rw [integral_mul_const, ha, one_mul]

/-- Every proper marginal is exactly independent although the joint
law vanishes on half of the configuration space. -/
theorem proper_marginal (hr : Integrable r (torusVolume 2))
    (hm : ∫ x, r x ∂torusVolume 2 = 1) (hs : ∫ x, spin x * r x ∂torusVolume 2 = 0)
    (a : Fin k ↪ Fin N) (hk : k < N) :
    marginalDensity (torusVolume 2) a (constrained r N) = productDensity k r := by
  let I := {i // i ∉ Set.range a}
  let m := Measure.pi (fun _ : I => torusVolume 2)
  have hI : 0 < Fintype.card I := by
    have he := Fintype.card_congr (splitLabels a)
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at he
    change k + Fintype.card I = N at he
    omega
  have hi : Integrable (fun z : I → Cell 2 => ∏ i, r (z i)) m :=
    Integrable.fintype_prod (f := fun _ => r) fun _ => hr
  have hj : Integrable (fun z : I → Cell 2 => ∏ i, spin (z i) * r (z i)) m :=
    Integrable.fintype_prod (f := fun _ => fun y => spin y * r y) fun _ => spin_integrable hr
  funext y
  simp only [marginalDensity, expand, split_productDensity]
  rw [integral_add (hi.const_mul _) (hj.const_mul _), integral_const_mul, integral_const_mul,
    integral_fintype_prod_eq_pow r, integral_fintype_prod_eq_pow (fun x => spin x * r x)]
  rw [hm, hs, one_pow, zero_pow hI.ne', mul_one, mul_zero, add_zero]

theorem joint_distance (hp : ∀ x, 0 < r x) (hm : ∫ x, r x ∂torusVolume 2 = 1) (N : ℕ) :
    (∫ x, |constrained r N x - productDensity N r x| ∂Measure.pi fun _ => torusVolume 2) = 1 := by
  refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans (integral_productDensity N hm)
  have hz : 0 < productDensity N r x := Finset.prod_pos fun i _ => hp (x i)
  rcases alternatives x with h|h <;>
    simp [constrained, h, two_mul, abs_of_pos hz]

end JabinWang.Checks.Parity
