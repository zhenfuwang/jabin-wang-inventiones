import JabinWang.SkewDiffFlux
import JabinWang.SkewParticleInvariance
import JabinWang.SolenoidalPerturbation

/-!
# Independence of the weak reference equation from the matrix representation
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

theorem Represents.add_divergence (h : Represents A D e) (hF : BoundedDivergence F f e) :
    BoundedDivergence (F + D) f e := by
  simpa only [add_zero] using hF.add h.divergence

theorem Represents.rate (h : Represents (A.diff A') D e) (hr : W1Slice (r t) B C)
    (hψ : PeriodicTest ψ) (hv : ∀ j, Integrable (torusVelocity κ F r e t j) (torusVolume d))
    (σ : ℝ) : referenceRate A κ F r e σ ψ t = referenceRate A' κ (F + D) r e σ ψ t := by
  have hi (j) : Integrable (fun x => r t x * torusVelocity κ F r e t j x *
      cellPartial j ψ x) (torusVolume d) := (hψ.partial j).integrable_mul_right
    ((hv j).mul_of_top_right (memLp_top_of_bound hr.integrable.aestronglyMeasurable B hr.bounded))
  have hj (j) := (hψ.partial j).integrable_mul_right (h.velocity_product hr j)
  have he (j x) : torusVelocity κ (F + D) r e t j x =
      torusVelocity κ F r e t j x + ⟪D x,e j⟫ := by
    simp only [torusVelocity,Pi.add_apply,inner_add_left]
    ring
  have hl : SingularFlow.flux κ (F + D) r e 0 ψ t = SingularFlow.flux κ F r e 0 ψ t +
      ∑ j, ∫ x, r t x * ⟪D x,e j⟫ * cellPartial j ψ x ∂torusVolume d := by
    simp only [SingularFlow.flux,cellFluxAction,he,mul_add,add_mul,
      integral_add (hi _) (hj _),zero_mul,add_zero,sum_add_distrib]
  rw [← h.diff_rate hr hψ κ F σ] at hl
  unfold referenceRate at *
  linarith only [hl]

theorem reference_iff_of_rate (hT : 0 ≤ T) {G : Cell d → E}
    (h : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ ψ, PeriodicTest ψ →
      referenceRate A κ F r e σ ψ t = referenceRate A' κ G r e σ ψ t) :
    ReferenceEquation A κ F r e σ T ↔ ReferenceEquation A' κ G r e σ T := by
  have he (φ : ℝ × Cell d → ℝ) (hφ : Test φ) :
      (∫ t in (0:ℝ)..T, referenceRate A κ F r e σ (fun x => φ (t,x)) t) =
        ∫ t in (0:ℝ)..T, referenceRate A' κ G r e σ (fun x => φ (t,x)) t := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [Set.uIoc_of_le hT,restrict_Ioc_eq_restrict_Icc]
    filter_upwards [h] with t ht
    exact ht _ (hφ.slice t)
  constructor
  · intro h₁ φ hd hp hc
    rw [← he φ ⟨hd,hp⟩]
    exact h₁ φ hd hp hc
  intro h₁ φ hd hp hc
  rw [he φ ⟨hd,hp⟩]
  exact h₁ φ hd hp hc

theorem SameDrift.reference_iff (h : SameDrift A A') (hr : W1Reference r T c B C)
    (hT : 0 ≤ T) : ReferenceEquation A κ F r e σ T ↔ ReferenceEquation A' κ F r e σ T :=
  reference_iff_of_rate hT (hr.spatial.mono fun _ ht _ hψ => h.rate ht hψ κ F e σ)

theorem Represents.reference_iff (h : Represents (A.diff A') D e) (hr : W1Reference r T c B C)
    (hT : 0 ≤ T) (he : Orthonormal ℝ e) (hk : NegSobolev κ) (hF : BoundedDivergence F f e) :
    ReferenceEquation A κ F r e σ T ↔ ReferenceEquation A' κ (F + D) r e σ T := by
  apply reference_iff_of_rate hT
  have hi : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ j,
      Integrable (torusVelocity κ F r e t j) (torusVolume d) :=
    ae_all_iff.mpr fun j => (SingularFlow.velocity_integrable hr he hF hk j).prod_right_ae
  filter_upwards [hr.spatial,hi] with t ht hv
  exact fun _ hψ => h.rate ht hψ hv σ

theorem Represents.ordinary_reference (h : Represents A D e) (hr : W1Reference r T c B C)
    (hT : 0 ≤ T) (he : Orthonormal ℝ e) (hk : NegSobolev κ) (hF : BoundedDivergence F f e) :
    ReferenceEquation A κ F r e σ T ↔ CompactFluxEquation κ (F + D) r e σ T := by
  have hu : Represents (A.diff 0) D e := A.diff_zero.symm ▸ h
  exact (hu.reference_iff hr hT he hk hF).trans (zero_reference_iff hr hT)

end Skew

end

end JabinWang
