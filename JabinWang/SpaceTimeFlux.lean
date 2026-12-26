import JabinWang.TorusReferenceData
import JabinWang.TorusTests

/-!
# Space-time tests for the reference flux equation

The initial pairing is written explicitly when the spatial test varies
with time. For a product test, the fundamental theorem of calculus
absorbs this pairing into the integral against the time derivative.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ContDiff

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Equation (2) for one space-time test, with the initial pairing. -/
def FluxTestIdentity (κ : KernelDistribution d) (F : Cell d → E)
    (r : ℝ → Cell d → ℝ) (e : Fin d → E) (σ t : ℝ) (φ : ℝ × Cell d → ℝ) : Prop :=
    (∫ s in (0 : ℝ)..t, ∫ x, r s x * deriv (fun q => φ (q, x)) s ∂torusVolume d) +
      (∫ x, r 0 x * φ (0, x) ∂torusVolume d) =
      -(∫ s in (0 : ℝ)..t, cellFluxAction (r s) (torusVelocity κ F r e s) σ (fun x => φ (s, x)))

/-- Equation (2) tested against smooth functions of time and position
that are periodic in space and vanish at the terminal time. -/
def SpaceTimeFluxEquation (κ : KernelDistribution d) (F : Cell d → E)
    (r : ℝ → Cell d → ℝ) (e : Fin d → E) (σ t : ℝ) : Prop :=
  ∀ φ : ℝ × Cell d → ℝ, ContDiff ℝ ∞ φ → SpacePeriodic φ → (∀ x, φ (t, x) = 0) →
    FluxTestIdentity κ F r e σ t φ

private theorem cellPartial_mul_const {ψ : Cell d → ℝ} (hψ : PeriodicTest ψ)
    (a : ℝ) (j : Fin d) :
    cellPartial j (fun x => ψ x * a) = fun x => cellPartial j ψ x * a := by
  funext x
  rw [cellPartial, fderiv_mul_const (hψ.1.differentiable (by simp) x),
    ContinuousLinearMap.smul_apply, smul_eq_mul, mul_comm]
  rfl

private theorem cellFluxAction_mul_const {ψ : Cell d → ℝ} (hψ : PeriodicTest ψ)
    (u : Cell d → ℝ) (v : Fin d → Cell d → ℝ) (σ a : ℝ) :
    cellFluxAction u v σ (fun x => ψ x * a) = cellFluxAction u v σ ψ * a := by
  unfold cellFluxAction
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cellPartial_mul_const hψ, cellPartial_mul_const (hψ.partial j)]
  simp only [← mul_assoc, integral_mul_const, add_mul]

variable {κ : KernelDistribution d} {F : Cell d → E} {r : ℝ → Cell d → ℝ}
  {e : Fin d → E} {σ t c : ℝ}

/-- Move the initial pairing into the time integral for a product test. -/
theorem FluxTestIdentity.product {ψ : Cell d → ℝ} {η : ℝ → ℝ}
    (he : FluxTestIdentity κ F r e σ t (fun z => ψ z.2 * η z.1))
    (ht : 0 ≤ t) (hr : TorusReferenceData r t c) (hψ : PeriodicTest ψ)
    (hη : ContDiff ℝ ∞ η) (hend : η t = 0) :
    let p := fun s => ∫ x, r s x * ψ x ∂torusVolume d
    (∫ s in (0 : ℝ)..t, (p s - p 0) * deriv η s) =
      -(∫ s in (0 : ℝ)..t, cellFluxAction (r s) (torusVelocity κ F r e s) σ ψ * η s) := by
  intro p
  unfold FluxTestIdentity at he
  obtain ⟨M, _, hs⟩ := hr.spatial
  have hi := hψ.density_pairing ht hr.measurable (hs.mono fun _ hq => hq.1)
  have hc := hη.continuous_deriv (by simp)
  have hd := hc.intervalIntegrable (μ := volume) 0 t
  simp only [deriv_const_mul_field, ← mul_assoc, integral_mul_const,
    cellFluxAction_mul_const hψ] at he
  simp only [sub_mul]
  rw [intervalIntegral.integral_sub (hi.mul_continuousOn hc.continuousOn) (hd.const_mul _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hη.differentiable (by simp) x) hd,
    hend, zero_sub, mul_neg, sub_neg_eq_add]
  exact he

/-- Product tests recover the formulation with the initial pairing
subtracted inside the time integral. -/
theorem SpaceTimeFluxEquation.toProducts (h : SpaceTimeFluxEquation κ F r e σ t)
    (ht : 0 ≤ t) (hr : TorusReferenceData r t c) : TorusFluxEquation κ F r e σ t := by
  intro ψ hψ η hη hend
  have he := h (fun z => ψ z.2 * η z.1) ((hψ.1.comp contDiff_snd).mul (hη.comp contDiff_fst))
    (fun b z => by simp only [Prod.snd_add, Prod.fst_add, add_zero, hψ.2 b z.2])
    (fun _ => by simp only [hend, mul_zero])
  exact FluxTestIdentity.product he ht hr hψ hη hend

end JabinWang
