import JabinWang.VorticityAffine
import JabinWang.AffineSobolev

/-!
# Affine symmetry of (4) for signed Sobolev data
-/

namespace JabinWang
namespace SquareGreen

open MeasureTheory Filter Set Inviscid
open scoped Topology ContDiff

noncomputable section

variable {r : ℝ → Cell 2 → ℝ} {T σ Γ c M s : ℝ} {φ : ℝ × Cell 2 → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem equation4_affine (hT : 0 ≤ T) (hm : Measurable (Function.uncurry r))
    (hi : Integrable (r 0) (torusVolume 2))
    (hs : ∀ᵐ s ∂volume.restrict (Icc 0 T), TorusSobolev (r s) M)
    (a b : ℝ) (heq : Equation4 (a * Γ) r σ T) :
    Equation4 Γ (affine a b r) σ T :=
  (equation4_iff_flux hT (hs.mono fun _ h => h.affine a b)).mpr
    (flux_affine hT hm hi hs a b ((equation4_iff_flux hT hs).mp heq))

/-- Invariance under addition of a spatial and temporal constant, as in (4). -/
theorem equation4_shift (hT : 0 ≤ T) (hm : Measurable (Function.uncurry r))
    (hi : Integrable (r 0) (torusVolume 2))
    (hs : ∀ᵐ s ∂volume.restrict (Icc 0 T), TorusSobolev (r s) M)
    (b : ℝ) (heq : Equation4 Γ r σ T) :
    Equation4 Γ (fun s x => r s x + b) σ T := by
  have he : affine 1 b r = fun s x => r s x + b := by funext s x; simp [affine]
  rw [← he]
  exact equation4_affine hT hm hi hs 1 b (by simpa using heq)

theorem equation4_shift_iff (hT : 0 ≤ T) (hm : Measurable (Function.uncurry r))
    (hi : Integrable (r 0) (torusVolume 2))
    (hs : ∀ᵐ s ∂volume.restrict (Icc 0 T), TorusSobolev (r s) M)
    (b : ℝ) : Equation4 Γ (fun s x => r s x + b) σ T ↔ Equation4 Γ r σ T := by
  refine ⟨fun heq => ?_, equation4_shift hT hm hi hs b⟩
  have ha : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      TorusSobolev (fun x => r s x + b) (|1| * M + |b|) := by
    filter_upwards [hs] with q hq
    simpa using hq.affine 1 b
  simpa using equation4_shift (r := fun s x => r s x + b) hT
    (hm.add measurable_const) (hi.add (integrable_const b)) ha (-b) heq

/-- Signed input data for (4) use the Sobolev hypotheses of Theorem 1.
There is no mass or lower bound constraint. -/
structure SignedData (r : ℝ → Cell 2 → ℝ) (T : ℝ) : Prop where
  measurable : Measurable (Function.uncurry r)
  periodic : ∀ b : Fin 2 → ℤ, Function.Periodic (r 0) (fun j => (b j : ℝ))
  initial : Integrable (r 0) (torusVolume 2)
  spatial : ∀ p : ℝ, 1 ≤ p → ∃ M, 0 ≤ M ∧ ∀ᵐ s ∂volume.restrict (Icc 0 T),
    TorusSobolevAt (r s) (ENNReal.ofReal p) M

theorem SignedData.slices (h : SignedData r T) :
    ∃ M, 0 ≤ M ∧ ∀ᵐ s ∂volume.restrict (Icc 0 T), TorusSobolev (r s) M := by
  obtain ⟨A, hA, hs⟩ := h.spatial _ (referenceExponent_mem 2)
  exact ⟨A, hA, hs.mono fun _ hq => (hq.canonical hA).1⟩

theorem SignedData.transformed (h : SignedData r T) (a b : ℝ) :
    SignedData (affine a b r) T := by
  refine ⟨(measurable_const.mul h.measurable).add measurable_const,
    fun n x => by simp only [affine, h.periodic n x],
    (h.initial.const_mul a).add (integrable_const _), fun p hp => ?_⟩
  obtain ⟨C, hC, hs⟩ := h.spatial p hp
  exact ⟨|a| * C + |b|, by positivity,
    hs.mono fun _ hq => hq.affine (ENNReal.one_le_ofReal.mpr hp) a b⟩

/-- Subtracting the initial mean gives the zero-mean initial condition
without changing the velocity or the vorticity equation. -/
theorem SignedData.center (h : SignedData r T) (hT : 0 ≤ T) (heq : Equation4 Γ r σ T) :
    let m := ∫ x, r 0 x ∂torusVolume 2
    let w := fun s x => r s x - m
    SignedData w T ∧ (∫ x, w 0 x ∂torusVolume 2) = 0 ∧ Equation4 Γ w σ T ∧
      ∀ s, flow Γ (w s) = flow Γ (r s) := by
  intro m w
  obtain ⟨A, _, hs⟩ := h.slices
  refine ⟨?_, ?_, ?_, fun q => ?_⟩
  · have he : w = affine 1 (-m) r := by funext; simp [w, affine, sub_eq_add_neg]
    rw [he]
    exact h.transformed _ _
  · simp only [w, integral_sub h.initial (integrable_const _), integral_const,
      measureReal_univ_eq_one, one_smul, m, sub_self]
  · simpa only [w, sub_eq_add_neg] using equation4_shift hT h.measurable h.initial hs (-m) heq
  · simpa only [w, sub_eq_add_neg] using flow_shift Γ (-m) r q

/-- Choose the shift from the Sobolev bound and the initial mass.
The same velocity then transports a positive probability density, with
the circulation rescaled by the reciprocal of the density scale. -/
theorem SignedData.normalize (h : SignedData r T) (hT : 0 ≤ T) (heq : Equation4 Γ r σ T) :
    ∃ a b : ℝ, 0 < a ∧ TorusReference (affine a b r) T a ∧
      Equation4 (Γ / a) (affine a b r) σ T ∧
      ∀ s, flow (Γ / a) (affine a b r s) = flow Γ (r s) := by
  obtain ⟨A,hA,hs⟩ := h.slices
  let B := sobolevGradientBound 2 A
  have hB : 0 ≤ B := sobolevGradientBound_nonneg 2 A
  let m := ∫ x, r 0 x ∂torusVolume 2
  let d := B + |m| + 1
  have hd : 0 < m + d := by unfold d; linarith [neg_le_abs m]
  let a := (m + d)⁻¹
  have ha : 0 < a := inv_pos.mpr hd
  have he : a * (Γ / a) = Γ := mul_div_cancel₀ Γ ha.ne'
  let b := a * d
  have hw := h.transformed a b
  refine ⟨a, b, ha, ⟨hw.measurable, hw.periodic, ?_, ?_, hw.spatial⟩, ?_, fun q => ?_⟩
  · unfold affine
    rw [integral_add (h.initial.const_mul a) (integrable_const _), integral_const_mul,
      integral_const, measureReal_univ_eq_one, one_smul]
    change a * m + a * d = 1
    rw [← mul_add]
    exact inv_mul_cancel₀ hd.ne'
  · filter_upwards [hs] with q hq
    obtain ⟨D,hD⟩ := torusSobolev_iff.mp hq
    have hb : ∀ᵐ x ∂torusVolume 2, ‖r q x‖ ≤ B :=
      ae_restrict_of_ae (hD.density.essential_bound hD.grad hD.weak.1)
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs] at hx
    have hh : 1 ≤ r q x + d := by unfold d; linarith [(abs_le.mp hx).1, abs_nonneg m]
    change a ≤ a * r q x + a * d
    rw [← mul_add]
    exact le_mul_of_one_le_right ha.le hh
  · exact equation4_affine hT h.measurable h.initial hs a b (he.symm ▸ heq)
  · rw [flow_affine, he]

end

end SquareGreen

end JabinWang
