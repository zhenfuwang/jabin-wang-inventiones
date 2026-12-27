import JabinWang.LogSineLaplacian
import JabinWang.InviscidLogGradient

/-!
# The two negative Sobolev conditions do not force Lipschitz regularity
-/

namespace JabinWang
namespace LogSine

open MeasureTheory Set Real Vortex Waves
open scoped ENNReal NNReal ContDiff

noncomputable section

/-- Recover the logarithm from the bounded potential and the horizontal
component of its force. This avoids a choice of values at the pole. -/
theorem stream_identity (x : Cell 2) :
    k * stream x = (k * potential x) * sine 0 x + (force 0 x - regular 0 x) * cosine 0 x := by
  simp only [force, ↓reduceIte, add_sub_cancel_left, singular, potential]
  nth_rw 1 [← mul_one (k * stream x), ← Waves.unit 0 x]
  ring

theorem horizontal_unbounded : ¬ MemLp (force 0) ∞ (torusVolume 2) := by
  intro h
  let M := (eLpNorm (force 0) ∞ (torusVolume 2)).toReal
  apply stream_not_memLp_top
  apply MemLp.of_bound stream_measurable.aestronglyMeasurable ((k * (2 * k) + (M + k)) / k)
  filter_upwards [cell_linf_bound h] with x hx
  rw [Real.norm_eq_abs, le_div_iff₀ k_pos, mul_comm, ← abs_of_pos k_pos,
    ← abs_mul, stream_identity]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_mul, abs_of_pos k_pos]
    exact (mul_le_of_le_one_right (mul_nonneg k_pos.le (abs_nonneg _)) (sine_bound 0 x)).trans
      (mul_le_mul_of_nonneg_left (potential_bound x) k_pos.le)
  rw [abs_mul, abs_of_pos k_pos]
  exact (mul_le_of_le_one_right (abs_nonneg _) (cosine_bound 0 x)).trans
    ((abs_sub _ _).trans (add_le_add hx (regular_bound 0 x)))

variable {v : Cell 2 → ℝ} {C : ℝ≥0}

/-- Even the horizontal component of this force cannot be represented
by a weak partial of a Lipschitz periodic function. -/
theorem no_lipschitz_primitive (hv : LipschitzWith C v)
    (hp : ∀ b : Fin 2 → ℤ, Function.Periodic v (fun i => (b i : ℝ)))
    (hw : TorusPartial v (force 0) 0) : False := by
  have hi : Integrable v (torusVolume 2) := hv.continuous.locallyIntegrable
    (μ := volume) |>.integrableOn_isCompact
      (isCompact_Icc (a := (0 : Cell 2)) (b := 1)) |>.mono_set
        (fun _ hx => ⟨fun j => (hx j trivial).1, fun j => (hx j trivial).2.le⟩)
  have hl : LocallyIntegrable (cellPartial 0 v) volume :=
    (locallyIntegrable_const (C : ℝ)).mono
      (measurable_fderiv_apply_const ℝ v _).aestronglyMeasurable
      (ae_of_all _ fun x => (lipschitz_partial_bound hv 0 x).trans (le_abs_self _))
  have he := (hw.weak_L1 hp hi (force_periodic 0) (force_integrable 0)).unique_ae
    (lipschitz_weak_partial hv 0) hv.continuous.locallyIntegrable
    (periodic_locallyIntegrable (force_periodic 0) (force_integrable 0)) hl
  apply horizontal_unbounded
  apply MemLp.of_bound (force_integrable 0).aestronglyMeasurable C
  filter_upwards [ae_restrict_of_ae he] with x hx
  rw [hx, Real.norm_eq_abs]
  exact lipschitz_partial_bound hv _ _

theorem no_lipschitz_version (hv : LipschitzWith C v)
    (hp : ∀ b : Fin 2 → ℤ, Function.Periodic v (fun i => (b i : ℝ)))
    (he : v =ᵐ[torusVolume 2] potential) : False := by
  apply no_lipschitz_primitive hv hp
  intro φ hφ
  rw [weak_partial 0 φ hφ]
  exact congrArg Neg.neg (integral_congr_ae (he.symm.mul (ae_eq_refl (cellPartial 0 φ))))

theorem not_lipschitz (C : ℝ≥0) : ¬ LipschitzWith C potential :=
  fun hv => no_lipschitz_primitive hv potential_periodic (weak_partial 0)

/-- A bounded periodic potential satisfying both interaction assumptions
of Theorem 1, with no Lipschitz periodic representative. -/
theorem counterexample :
    MemLp potential ∞ (torusVolume 2) ∧
    NegSobolev (gradientDistribution potential) ∧
    NegSobolev (kernelDiv (gradientDistribution potential)) ∧
    ¬ ∃ (v : Cell 2 → ℝ) (C : ℝ≥0), LipschitzWith C v ∧
      (∀ b : Fin 2 → ℤ, Function.Periodic v (fun i => (b i : ℝ))) ∧
      v =ᵐ[torusVolume 2] potential := by
  refine ⟨potential_memLp, potential_mem, divergence_mem, ?_⟩
  rintro ⟨_,_,hv,hp,he⟩
  exact no_lipschitz_version hv hp he

end

end LogSine

end JabinWang
