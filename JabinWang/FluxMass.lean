import JabinWang.TorusFlux
import JabinWang.WeakTimeBalance

/-!
# Conservation of mass from the reference equation

The time-dependent pairing is integrable by the spatial L¹ bound.
The constant spatial test then gives a weak time balance with zero source.
-/

namespace JabinWang
open MeasureTheory Set

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {κ : KernelDistribution d} {F : Cell d → E} {r : ℝ → Cell d → ℝ}
  {e : Fin d → E} {σ t M : ℝ}

theorem PeriodicTest.density_pairing {ψ : Cell d → ℝ} (hψ : PeriodicTest ψ)
    (ht : 0 ≤ t) (hm : Measurable (Function.uncurry r))
    (hr : ∀ᵐ s ∂volume.restrict (Icc 0 t), CellLp (r s) M) :
    IntervalIntegrable (fun s => ∫ x, r s x * ψ x ∂torusVolume d) volume 0 t := by
  obtain ⟨B, hb⟩ := hψ.bounded
  have hB := (norm_nonneg _).trans (hb 0)
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
  have hmeas := hm.mul (hψ.1.continuous.measurable.comp measurable_snd)
  refine Integrable.of_bound hmeas.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    (M * B) ?_
  filter_upwards [hr] with s hs
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ x, ‖r s x‖ * B ∂torusVolume d := by
      refine integral_mono (hψ.integrable_mul_right hs.first.1).norm
        (hs.first.1.norm.mul_const B) fun x => ?_
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _))
    _ ≤ M * B := by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right hs.first.2 hB

/-- The initial mass is propagated to almost every time. -/
theorem TorusFluxEquation.mass (h : TorusFluxEquation κ F r e σ t) (ht : 0 ≤ t)
    (hm : Measurable (Function.uncurry r))
    (hr : ∀ᵐ s ∂volume.restrict (Icc 0 t), CellLp (r s) M) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t),
      (∫ x, r s x ∂torusVolume d) = ∫ x, r 0 x ∂torusVolume d := by
  have hψ : PeriodicTest (fun _ : Cell d => (1 : ℝ)) := ⟨contDiff_const, fun _ _ => rfl⟩
  have hw : WeakTimeBalance (fun s => ∫ x, r s x ∂torusVolume d) (fun _ => 0) t := by
    refine ⟨?_, fun _ => 0, intervalIntegrable_const, ae_of_all _ fun _ => by simp, ?_⟩
    · simpa only [mul_one] using hψ.density_pairing ht hm hr
    · intro η hη hend
      have hc (j : Fin d) (a : ℝ) : cellPartial j (fun _ : Cell d => a) = fun _ => 0 := by
        funext x
        simp [cellPartial]
      simpa [cellFluxAction, hc] using h _ hψ η hη hend
  exact (hw.endpoints ht).mono fun _ hs => sub_eq_zero.mp hs

end JabinWang
