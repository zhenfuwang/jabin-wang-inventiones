import JabinWang.InviscidAveragePairing
import JabinWang.InviscidWeakLog

/-!
# Spatial derivatives of time-averaged densities

Testing on a single cell commutes with time averaging. The estimates
for the spatial derivatives hold with the original constants at every
positive averaging length.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set
open scoped ContDiff

variable {d : ℕ} {p : ℝ × Cell d → ℝ} {g : ℝ → Fin d → Cell d → ℝ} {B C c h : ℝ}

structure RegularDensity (p : ℝ × Cell d → ℝ) (g : ℝ → Fin d → Cell d → ℝ) (c B C : ℝ) :
    Prop where
  continuous : Continuous p
  slices : ∀ q, RegularSlice (fun x => p (q, x)) (g q) c C
  measurable : ∀ j, Measurable (fun z : ℝ × Cell d => g z.1 j z.2)
  bounded : ∀ z, ‖p z‖ ≤ B

noncomputable def averageGradient (h : ℝ) (g : ℝ → Fin d → Cell d → ℝ)
    (q : ℝ) (j : Fin d) (x : Cell d) :=
  timeAverage h (fun z => g z.1 j z.2) (q, x)

namespace RegularDensity

theorem lower (r : RegularDensity p g c B C) (z : ℝ × Cell d) : c ≤ p z :=
  (r.slices z.1).lower z.2

theorem grad_bound (r : RegularDensity p g c B C) (j) (z : ℝ × Cell d) :
    ‖g z.1 j z.2‖ ≤ C := (r.slices z.1).bound j z.2

theorem local_grad (r : RegularDensity p g c B C) (j) :
    LocallyIntegrable (fun z => g z.1 j z.2) (cellTimeVolume d) :=
  bounded_local (r.measurable j) (r.grad_bound j)

theorem periodic (r : RegularDensity p g c B C) : SpacePeriodic p := by
  intro b z
  change p (z.1 + 0, z.2 + fun j => (b j : ℝ)) = p z
  rw [add_zero]
  exact (r.slices z.1).periodic b z.2

theorem grad_periodic (r : RegularDensity p g c B C) (j) :
    SpacePeriodic (fun z : ℝ × Cell d => g z.1 j z.2) := by
  intro b z
  simpa using (r.slices z.1).periodic_grad j b z.2

theorem average_partial (r : RegularDensity p g c B C) (hh : 0 < h) (q : ℝ) (j : Fin d) :
    TorusPartial (fun x => timeAverage h p (q, x)) (averageGradient h g q j) j := by
  intro ψ hψ
  unfold averageGradient
  rw [average_pair (r.local_grad j) hψ hh, average_pair r.continuous.locallyIntegrable
    (hψ.partial j) hh]
  simp_rw [show ∀ u, (∫ x, g u j x * ψ x ∂torusVolume d) =
    -(∫ x, p (u, x) * cellPartial j ψ x ∂torusVolume d) from
      fun u => (r.slices u).weak j ψ hψ, intervalIntegral.integral_neg, mul_neg]

theorem average (r : RegularDensity p g c B C) (hh : 0 < h) :
    RegularDensity (timeAverage h p) (averageGradient h g) c B C := by
  have hm (j) := timeAverage_measurable (r.measurable j) h
  have hc := timeAverage_continuous r.continuous h
  refine ⟨hc, ?_, hm, timeAverage_bound r.bounded hh⟩
  intro q
  refine ⟨⟨?_, average_integrable r.continuous.locallyIntegrable hh q, ?_,
    fun j => average_integrable (r.local_grad j) hh q, r.average_partial hh q⟩,
    hc.comp (continuous_const.prodMk continuous_id),
    fun x => average_lower r.continuous r.lower hh (q, x),
    fun j => (hm j).comp (measurable_const.prodMk measurable_id),
    fun j x => timeAverage_bound (r.grad_bound j) hh (q, x)⟩
  · intro b x
    simpa using timeAverage_periodic (r.periodic b) h (q, x)
  · intro j b x
    simpa [averageGradient] using timeAverage_periodic (r.grad_periodic j b) h (q, x)

theorem weak_space (r : RegularDensity p g c B C) (j) :
    WeakPartial (cellTimeVolume d) p (fun z => g z.1 j z.2) (spaceAxis j) :=
  weakPartial_space_of_slices r.continuous.locallyIntegrable (r.local_grad j)
    (ae_of_all _ fun q => (r.slices q).weak_cover j)

theorem averaged_test (r : RegularDensity p g c B C) (hh : 0 < h) :
    LipschitzTest (timeAverage h p) (timeQuotient h p) (averageGradient h g) C := by
  have hr := r.average hh
  exact ⟨hr.continuous, hr.periodic, ⟨B, hr.bounded⟩, average_weak_time r.continuous h,
    (quotient_continuous r.continuous h).measurable, ⟨_, timeQuotient_bound r.bounded h⟩,
    hr.weak_space, hr.measurable, fun j q x => (hr.slices q).bound j x⟩

end RegularDensity
end JabinWang.Inviscid
