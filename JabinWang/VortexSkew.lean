import JabinWang.VortexLog
import JabinWang.BiotSavart

/-!
# No bounded skew potential for a nontrivial vortex

A two-dimensional skew matrix has one independent entry. Its row
divergence determines both partial derivatives of that entry. For
a vortex, subtracting the singular logarithm leaves a function whose
gradient is bounded by the regular correction. The logarithm therefore
rules out a bounded skew representation, even though a bounded matrix
representation exists.
-/

namespace JabinWang.Vortex
open MeasureTheory Filter
open scoped ENNReal

variable {A : Fin 2 → Cell 2 → ℝ} {V : Fin 2 → Fin 2 → Cell 2 → ℝ}
  {R : Fin 2 → Cell 2 → ℝ} {u : Cell 2 → ℝ} {α : ℝ}

private theorem skew_partial (hp : IsPotential (functionKernel A) V) (hs : SkewOnCell V)
    (hu : u =ᵐ[torusVolume 2] V 1 0) (j : Fin 2) :
    TorusPartial u (fun x => rotation (other j) * A (other j) x) j := by
  intro φ hφ
  have hdiag (i : Fin 2) :
      (∫ x, V i i x * cellPartial i φ x ∂torusVolume 2) = 0 := by
    refine (integral_congr_ae (g := fun _ => (0 : ℝ)) ?_).trans (integral_zero _ _)
    filter_upwards [hs i i] with x hx
    rw [show V i i x = 0 by linarith, zero_mul]
  have h₀ : (∫ x, V 1 0 x * cellPartial 0 φ x ∂torusVolume 2) =
      ∫ x, u x * cellPartial 0 φ x ∂torusVolume 2 :=
    integral_congr_ae (hu.symm.mul (ae_eq_refl _))
  have h₁ : (∫ x, V 0 1 x * cellPartial 1 φ x ∂torusVolume 2) =
      -(∫ x, u x * cellPartial 1 φ x ∂torusVolume 2) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [hs 0 1, hu] with x hx he
    rw [hx, he, neg_mul]
  simp only [mul_assoc, integral_const_mul]
  change rotation (other j) * functionKernel A (other j) φ = _
  rw [hp _ _ hφ, Fin.sum_univ_two]
  fin_cases j <;> simp [rotation, other, hdiag, h₀, h₁]

private noncomputable def remainderGradient (R : Fin 2 → Cell 2 → ℝ) (j : Fin 2) (x : Cell 2) :=
  rotation (other j) * lift (R (other j)) x

private theorem remainder_partial (h : Correction R)
    (hp : IsPotential (functionKernel (biotSavart α R)) V) (hs : SkewOnCell V)
    (hu : u =ᵐ[torusVolume 2] V 1 0) (hi : Integrable u (torusVolume 2)) (j : Fin 2) :
    TorusPartial (fun x => u x - α * stream x) (remainderGradient R j) j := by
  intro φ hφ
  have hd := skew_partial hp hs hu j φ hφ
  have he (x : Cell 2) : rotation (other j) * biotSavart α R (other j) x * φ x =
      α * (radial j x * φ x) + remainderGradient R j x * φ x := by
    rw [biotSavart, velocity, other_other, remainderGradient]
    fin_cases j <;> simp [rotation, other] <;> ring
  have hg : Integrable (remainderGradient R j) (torusVolume 2) :=
    (lift_integrable (h.regular (other j)).continuous).const_mul _
  simp only [he] at hd
  rw [integral_add ((hφ.integrable_mul_right (radial_lines j).integrable).const_mul _)
    (hφ.integrable_mul_right hg), integral_const_mul, stream_partial j _ hφ] at hd
  simp only [sub_mul, mul_assoc]
  rw [integral_sub ((hφ.partial j).integrable_mul_right hi)
    (((hφ.partial j).integrable_mul_right stream_integrable).const_mul _), integral_const_mul]
  linarith only [hd]

theorem Correction.no_bounded_skew (h : Correction R) (hα : α ≠ 0)
    (hp : IsPotential (functionKernel (biotSavart α R)) V) (hs : SkewOnCell V) :
    ¬ MemLp (V 1 0) ∞ (torusVolume 2) := by
  intro hv
  obtain ⟨u, _, hu, he⟩ := cell_periodic_version hv.1.aemeasurable
  have hmem : MemLp u ∞ (torusVolume 2) := hv.ae_eq he.symm
  have hi := hmem.integrable le_top
  obtain ⟨B, hB, hb⟩ := h.bound
  have hr : MemLp (fun x => u x - α * stream x) ∞ (torusVolume 2) := by
    apply TorusPartial.memLp_top hB _ (hi.sub (stream_integrable.const_mul α))
      (remainder_partial h hp hs he hi)
    · intro j b x
      simp only [remainderGradient, lift_periodic _ b x]
    · exact fun j => (lift_integrable (h.regular (other j)).continuous).const_mul _
    · intro j x
      simpa only [remainderGradient, abs_mul, rotation_abs, one_mul] using hb (other j) x
    · intro b x
      simp only [Pi.sub_apply, hu b x, stream_periodic b x]
  apply stream_not_memLp_top
  apply ((hmem.sub hr).const_mul α⁻¹).ae_eq
  exact ae_of_all _ fun x => by simp [hα]

end JabinWang.Vortex
