import JabinWang.DelortSwap

/-!
# Delort's prescription for the full particle equation

Each pair is tested against the difference under its transposition.
For every smooth joint observable the resulting integrand is bounded
on the slab. This uses only the bound on distance times velocity.
-/

namespace JabinWang.Inviscid
open MeasureTheory Finset Set
open scoped RealInnerProductSpace

variable {N d : ℕ} {K : Fin d → Cell d → ℝ} {A t : ℝ}
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {φ : ℝ × (Fin N → Cell d) → ℝ}

noncomputable def swapped (i l : Fin N) (z : ℝ × (Fin N → Cell d)) :=
  (z.1, z.2 ∘ Equiv.swap i l)

noncomputable def delortPair (K : Fin d → Cell d → ℝ)
    (φ : ℝ × (Fin N → Cell d) → ℝ) (i l : Fin N) (j : Fin d) (z : ℝ × (Fin N → Cell d)) :=
  (particlePartial φ i j z - particlePartial φ i j (swapped i l z)) *
    K j (z.2 i - z.2 l) / 2

noncomputable def delortDrift (K : Fin d → Cell d → ℝ)
    (φ : ℝ × (Fin N → Cell d) → ℝ) (z : ℝ × (Fin N → Cell d)) :=
  (∑ i, ∑ l, ∑ j, delortPair K φ i l j z) / N

theorem OddVelocity.delort_top (h : OddVelocity K A) (hm : ∀ j, Measurable (K j))
    (hφ : MovingConfiguration φ) (i l : Fin N) (j : Fin d) :
    MemLp (delortPair K φ i l j) ⊤ (particleLaw (jointVolume N d) ρ t) := by
  have hψ := moving_partial hφ i j
  obtain ⟨C, hC, hb⟩ := swap_bound hψ t
  have hv := hψ.smooth.continuous.measurable
  have hs : Measurable (swapped (d := d) i l) :=
    measurable_fst.prodMk (measurable_pi_lambda _ fun k =>
      (measurable_pi_apply (Equiv.swap i l k)).comp measurable_snd)
  have hk : Measurable (fun z : ℝ × (Fin N → Cell d) => K j (z.2 i - z.2 l)) :=
    (hm j).comp (show Measurable (fun z : ℝ × (Fin N → Cell d) => z.2 i - z.2 l) by fun_prop)
  refine memLp_top_of_bound (((hv.sub (hv.comp hs)).mul hk).div_const
    (2 : ℝ)).aestronglyMeasurable (A * C / 2) ?_
  filter_upwards [particleLaw_time (jointVolume N d) ρ t] with z hz
  rw [Real.norm_eq_abs, delortPair, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine div_le_div_of_nonneg_right ?_ zero_le_two
  refine (mul_le_mul_of_nonneg_right (hb z.1 hz z.2 i l) (abs_nonneg _)).trans ?_
  rw [mul_comm C, mul_right_comm, mul_comm ‖_‖]
  exact mul_le_mul_of_nonneg_right (h.size _ _) hC

theorem OddVelocity.delort_integrable (h : OddVelocity K A) (hm : ∀ j, Measurable (K j))
    (hp : ProbabilityData ρ t) (hφ : MovingConfiguration φ) :
    Integrable (delortDrift K φ) (particleLaw (jointVolume N d) ρ t) := by
  haveI := hp.spacetime_finite le_rfl
  exact (integrable_finset_sum univ fun i _ => integrable_finset_sum univ fun l _ =>
    integrable_finset_sum univ fun j _ =>
      (h.delort_top (ρ := ρ) (t := t) hm hφ i l j).integrable le_top).div_const _

theorem jointDrift_full (hz : ∀ j, K j 0 = 0) (φ : ℝ × (Fin N → Cell d) → ℝ)
    (z : ℝ × (Fin N → Cell d)) :
    jointDrift K φ z =
      (∑ i, ∑ l, ∑ j, particlePartial φ i j z * K j (z.2 i - z.2 l)) / N := by
  simp only [jointDrift, ← sum_div]
  apply congrArg (· / (N : ℝ))
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := Finset.univ) (t := Finset.univ)]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_erase_add _ (fun l => particlePartial φ i j z * K j (z.2 i - z.2 l)) (mem_univ i)]
  simp only [sub_self, hz, mul_zero, add_zero, particlePartial]

theorem OddVelocity.delort_eq (h : OddVelocity K A) (hφ : MovingConfiguration φ)
    (hv : InvariantTest φ) : delortDrift K φ = jointDrift K φ := by
  funext z
  let W := fun i l => ∑ j, particlePartial φ i j z * K j (z.2 i - z.2 l)
  have he (i l) : (∑ j, delortPair K φ i l j z) = (W i l + W l i) / 2 := by
    unfold W
    rw [← sum_add_distrib, sum_div]
    refine sum_congr rfl fun j _ => ?_
    have hh : K j (z.2 l - z.2 i) = -K j (z.2 i - z.2 l) := by
      rw [← neg_sub, h.odd]
    rw [delortPair, swapped, hv.partial_swap hφ, hh]
    ring
  rw [jointDrift_full h.zero, delortDrift]
  simp only [he, ← sum_div, sum_add_distrib]
  change ((∑ i, ∑ l, W i l) + (∑ i, ∑ l, W l i)) / 2 / N = (∑ i, ∑ l, W i l) / N
  rw [sum_comm (f := fun i l => W l i)]
  ring

end JabinWang.Inviscid
