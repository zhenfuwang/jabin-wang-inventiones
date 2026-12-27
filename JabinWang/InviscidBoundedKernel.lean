import JabinWang.InviscidEssential
import JabinWang.IntegrableFlux

/-!
# Joint normalization of a bounded kernel and its divergence

If the kernel is also odd almost everywhere, clipping the normalized
odd representative preserves the pointwise symmetry needed for the
antisymmetrized particle equation. The reference convolution is
unchanged at every spatial position.
-/

namespace JabinWang.Inviscid
open MeasureTheory

variable {d : ℕ} {K J : Fin d → Cell d → ℝ} {D H : Cell d → ℝ} {A L : ℝ}

theorem EssentialKernel.normalize_bounded (h : EssentialKernel K D A L) (hd : 0 < d)
    (hb : ∀ j, ∀ᵐ x ∂torusVolume d, |K j x| ≤ A) :
    ∃ J H, NormalizedKernel K J D H A L ∧ ∀ j x, |J j x| ≤ A := by
  obtain ⟨U,H,hu⟩ := h.normalize hd
  let V := fun j x => if |U j x| ≤ A then U j x else 0
  have hv (j x) : |V j x| ≤ A := by
    unfold V
    split
    · assumption
    · simpa only [abs_zero] using h.nonneg
  have hm (j) : Measurable (V j) :=
    Measurable.ite (measurableSet_le (hu.kernel.measurable j).abs measurable_const)
      (hu.kernel.measurable j) measurable_const
  have hp (j) (b : Fin d → ℤ) : Function.Periodic (V j) (fun k => (b k : ℝ)) :=
    fun x => by simp only [V, hu.kernel.periodic j b x]
  have he (j) : K j =ᵐ[volume] V j := by
    filter_upwards [hu.agree j, periodic_ae_bound (h.periodic j) (hb j)] with x hx hax
    simp only [V, ← hx, if_pos hax]
  have hw : VelocityBound V A := Or.inl hv
  refine ⟨V,H,⟨he, hu.agree_div, ?_, hw, hu.bound, fun j => ?_, hu.zero_div, ?_⟩,hv⟩
  · apply hw.kernel hm hp hu.kernel.divergence.measurable hu.kernel.divergence.periodic hu.bound
    intro φ hφ
    rw [← functionKernel_congr he, functionKernel_congr hu.agree,
      hu.kernel.divergence.action φ hφ]
  · simp [V,hu.zero]
  · intro ho
    have hodd := hu.odd ho
    refine ⟨h.nonneg, fun j x => ?_, fun j x => ?_⟩
    · simp only [V, hodd.odd j x, abs_neg]
      split <;> simp
    · unfold V
      split
      · exact hodd.size j x
      · simpa only [abs_zero, zero_mul] using h.nonneg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {r : ℝ → Cell d → ℝ} {e : Fin d → E} {σ t : ℝ}

theorem functionFlux_congr (h : FunctionFluxEquation K F r e σ t)
    (he : ∀ j, K j =ᵐ[volume] J j) : FunctionFluxEquation J F r e σ t := by
  have hv : functionVelocity J F r e = functionVelocity K F r e := by
    have hi (q) (j : Fin d) (x : Cell d) :
        (∫ y, J j y * r q (x-y) ∂torusVolume d) = ∫ y, K j y * r q (x-y) ∂torusVolume d :=
      integral_congr_ae (ae_restrict_of_ae ((he j).symm.mul (ae_eq_refl _)))
    funext q j x
    simp only [functionVelocity, hi]
  unfold FunctionFluxEquation
  rw [hv]
  exact h

end JabinWang.Inviscid
