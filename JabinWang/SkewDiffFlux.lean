import JabinWang.SkewReferencePairing

/-!
# Rewriting the difference of two matrix fluxes
-/

namespace JabinWang

open MeasureTheory Filter Inviscid
open Set (Icc Ioc Ico Ioo)
open Finset
open Existence (Config SpaceTime base region dx dx_moving moving_top)
open scoped RealInnerProductSpace ENNReal Topology

noncomputable section

namespace Skew

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q ρ : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s T σ τ c B C R G : ℝ} {p : Cell d → ℝ}
  {g : ℝ → Fin d → Cell d → ℝ} {u : ℕ → ℝ → Fin d → Cell d → ℝ}

variable {A A' : Potential d} {D : Cell d → E} {ψ : Cell d → ℝ} {V : Fin d → Cell d → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Cell d} {b : Ω → ℝ}
  {y H : Fin d → Ω → ℝ} {J : Fin d → Fin d → Ω → ℝ}

theorem Potential.diff_act (A A' : Potential d) (σ : ℝ) (j : Fin d) (x : Cell d) :
    (A.diff A').act 0 V j x = A.act σ V j x - A'.act σ V j x := by
  simp only [act,diff,zero_mul,zero_add,sub_mul,sum_sub_distrib]
  ring

/-- This identity needs no integrability of the original external
velocity. Only the matrix part of the flux changes. -/
theorem diff_rate (A A' : Potential d) (hr : TorusW11 (r t) V)
    (hψ : PeriodicTest ψ) (κ : KernelDistribution d) (F : Cell d → E) (e : Fin d → E) (σ : ℝ) :
    referenceRate A κ F r e σ ψ t - referenceRate A' κ F r e σ ψ t =
      -(∑ j, ∫ x, (A.diff A').act 0 V j x * cellPartial j ψ x ∂torusVolume d) := by
  have hi (M : Potential d) (j) :=
    (hψ.partial j).integrable_mul_right (M.act_integrable hr.integrable_grad σ j)
  rw [rate_at (g := fun _ => V) A hr, rate_at (g := fun _ => V) A' hr]
  simp only [Potential.flux,A.diff_act A' σ,sub_mul,
    integral_sub (hi A _) (hi A' _),sum_sub_distrib]
  ring

theorem Represents.velocity_product (h : Represents A D e) (hr : W1Slice p B C) (j : Fin d) :
    Integrable (fun x => p x * ⟪D x,e j⟫) (torusVolume d) :=
  (h.integrable.inner_const (e j)).mul_of_top_right
    (memLp_top_of_bound hr.integrable.aestronglyMeasurable B hr.bounded)

theorem Represents.diff_rate (h : Represents (A.diff A') D e) (hr : W1Slice (r t) B C)
    (hψ : PeriodicTest ψ) (κ : KernelDistribution d) (F : Cell d → E) (σ : ℝ) :
    referenceRate A κ F r e σ ψ t - referenceRate A' κ F r e σ ψ t =
      ∑ j, ∫ x, r t x * ⟪D x,e j⟫ * cellPartial j ψ x ∂torusVolume d := by
  obtain ⟨V,hV,_⟩ := hr.gradient
  exact (Skew.diff_rate A A' hV hψ κ F e σ).trans
    (h.cell hV hψ (h.velocity_product hr)).symm

theorem SameDrift.rate (h : SameDrift A A') (hr : W1Slice (r t) B C)
    (hψ : PeriodicTest ψ) (κ : KernelDistribution d) (F : Cell d → E) (e : Fin d → E) (σ : ℝ) :
    referenceRate A κ F r e σ ψ t = referenceRate A' κ F r e σ ψ t := by
  apply sub_eq_zero.mp
  rw [(h.zero e).diff_rate hr hψ κ F σ]
  simp

end Skew

end

end JabinWang
