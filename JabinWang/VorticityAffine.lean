import JabinWang.VorticityTime

/-!
# Constant shifts of vorticity and changes of circulation
-/

namespace JabinWang
namespace SquareGreen

open MeasureTheory Filter Set Inviscid
open scoped Topology ContDiff

noncomputable section

variable {r : ℝ → Cell 2 → ℝ} {T σ Γ c M s : ℝ} {φ : ℝ × Cell 2 → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem add_zero_integral {f g : Cell 2 → ℝ} (hg : Integrable g (torusVolume 2))
    (hz : (∫ x, g x ∂torusVolume 2) = 0) :
    (∫ x, f x + g x ∂torusVolume 2) = ∫ x, f x ∂torusVolume 2 := by
  by_cases hf : Integrable f (torusVolume 2)
  · rw [integral_add hf hg, hz, add_zero]
  have h : ¬ Integrable (fun x => f x + g x) (torusVolume 2) := by
    intro he
    apply hf
    have hh : Integrable (f + g) (torusVolume 2) := he
    simpa using hh.sub hg
  rw [integral_undef h, integral_undef hf]

/-- Adding a constant leaves the induced velocity unchanged. Scaling
the vorticity is equivalent to scaling the circulation. -/
theorem flow_affine (Γ a b : ℝ) (r : ℝ → Cell 2 → ℝ) (s : ℝ) :
    flow Γ (affine a b r s) = flow (a * Γ) (r s) := by
  funext i x
  have hk := (biot_integrable Γ).density i
  have hz : (∫ y, biot Γ i (x - y) * b ∂torusVolume 2) = 0 := by
    rw [integral_mul_const, integral_cell_sub hk.periodic x, biot_mean, zero_mul]
  have he (y : Cell 2) : biot Γ i (x - y) * affine a b r s y =
      biot (a * Γ) i (x - y) * r s y + biot Γ i (x - y) * b := by
    rw [affine, biot, biot, kernel_profile, kernel_profile]
    ring
  unfold flow Inviscid.cellConvolution
  simp only [he]
  exact add_zero_integral ((hk.left x).mul_const b) hz

theorem flow_shift (Γ b : ℝ) (r : ℝ → Cell 2 → ℝ) (s : ℝ) :
    flow Γ (fun x => r s x + b) = flow Γ (r s) := by
  simpa only [show affine 1 b r s = fun x => r s x + b by funext; simp [affine],
    one_mul] using flow_affine Γ 1 b r s

private theorem action_affine (Γ a b σ : ℝ) (hs : TorusSobolev (r s) M)
    {ψ : Cell 2 → ℝ} (hψ : PeriodicTest ψ) :
    cellFluxAction (affine a b r s) (flow Γ (affine a b r s)) σ ψ =
      a * cellFluxAction (r s) (flow (a * Γ) (r s)) σ ψ := by
  let u := flow (a * Γ) (r s)
  obtain ⟨D,hD⟩ := torusSobolev_iff.mp hs
  have hi := hs.1.first.1
  have hu : ∀ j, Integrable (u j) (torusVolume 2) := flow_integrable _ hi
  have hb : ∀ᵐ x ∂torusVolume 2, ‖r s x‖ ≤ sobolevGradientBound 2 M :=
    ae_restrict_of_ae (hD.density.essential_bound hD.grad hD.weak.1)
  have hu' (j) := (hu j).bdd_mul' hD.density.measurable.aestronglyMeasurable hb
  have he (j : Fin 2) :
      ((∫ x, affine a b r s x * u j x * cellPartial j ψ x ∂torusVolume 2) +
        σ * (∫ x, affine a b r s x * cellPartial j (cellPartial j ψ) x ∂torusVolume 2)) =
      a * ((∫ x, r s x * u j x * cellPartial j ψ x ∂torusVolume 2) +
        σ * (∫ x, r s x * cellPartial j (cellPartial j ψ) x ∂torusVolume 2)) +
      b * (∫ x, u j x * cellPartial j ψ x ∂torusVolume 2) := by
    have hd := (hψ.partial j).partial j
    simp only [affine, add_mul, mul_assoc a, mul_assoc b]
    rw [integral_add (((hψ.partial j).integrable_mul_right (hu' j)).const_mul a)
        (((hψ.partial j).integrable_mul_right (hu j)).const_mul b),
      integral_add ((hd.integrable_mul_right hi).const_mul a) (hd.integrable.const_mul b)]
    simp only [integral_const_mul, (hψ.partial j).integral_partial]
    ring
  have hv : ∑ j, (∫ x, u j x * cellPartial j ψ x ∂torusVolume 2) = 0 :=
    neg_eq_zero.mp (flow_divergence (a * Γ) hi ψ hψ)
  rw [flow_affine, cellFluxAction, cellFluxAction]
  simp only [u] at he hv
  simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, hv, mul_zero, add_zero]

theorem slab_L1 (hm : Measurable (Function.uncurry r))
    (hs : ∀ᵐ s ∂volume.restrict (Icc 0 T), TorusSobolev (r s) M) :
    Integrable (Function.uncurry r) ((volume.restrict (Icc 0 T)).prod (torusVolume 2)) := by
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨hs.mono fun _ h => h.1.first.1, ?_⟩
  refine Integrable.of_bound hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable M ?_
  filter_upwards [hs] with q hq
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact hq.1.first.2

/-- The affine symmetry in conservative form. The time integration
includes the shift at the initial time. -/
theorem flux_affine (hT : 0 ≤ T) (hm : Measurable (Function.uncurry r))
    (hi : Integrable (r 0) (torusVolume 2))
    (hs : ∀ᵐ s ∂volume.restrict (Icc 0 T), TorusSobolev (r s) M)
    (a b : ℝ) (heq : VorticityFlux (a * Γ) r σ T) :
    VorticityFlux Γ (affine a b r) σ T := by
  intro ψ hc hp ht
  have he : (∫ s in (0 : ℝ)..T, cellFluxAction (affine a b r s)
      (flow Γ (affine a b r s)) σ (fun x => ψ (s, x))) =
      ∫ s in (0 : ℝ)..T, a * cellFluxAction (r s) (flow (a * Γ) (r s)) σ (fun x => ψ (s, x)) := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hT, restrict_Ioc_eq_restrict_Icc]
    exact hs.mono fun q hq => action_affine Γ a b σ hq (slice_test hc hp q)
  rw [timePair_affine hT hc hp ht hi (slab_L1 hm hs), heq ψ hc hp ht, he,
    intervalIntegral.integral_const_mul, mul_neg]

end

end SquareGreen

end JabinWang
