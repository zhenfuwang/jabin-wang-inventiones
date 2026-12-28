import JabinWang.SkewReferenceZero
import JabinWang.SkewReferenceBalance
import JabinWang.SkewRepresentative

/-!
# Tangential distributional perturbations of a reference velocity
-/

namespace JabinWang

open MeasureTheory Filter Inviscid SingularFlow
open Set (Icc Ioc Ico Ioo)
open Finset
open scoped RealInnerProductSpace ENNReal Topology

noncomputable section

namespace Skew

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q ρ : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s T σ τ c B C R G h : ℝ} {p a b : ℝ × Cell d → ℝ}
  {g : ℝ → Fin d → Cell d → ℝ} {u : ℕ → ℝ → Fin d → Cell d → ℝ}

variable {A : Potential d} {ψ : Cell d → ℝ}

theorem rate_at (A : Potential d) (hr : TorusW11 (r t) (g t))
    (κ : KernelDistribution d) (F : Cell d → E) (e : Fin d → E) (σ : ℝ) (ψ : Cell d → ℝ) :
    referenceRate A κ F r e σ ψ t = SingularFlow.flux κ F r e 0 ψ t -
      ∑ j, ∫ x, A.flux σ g t j x * cellPartial j ψ x ∂torusVolume d := by
  refine congrArg (_ - ·) (sum_congr rfl fun j _ => integral_congr_ae ?_)
  filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr (canonical_gradient hr))] with x hx
  simp only [Potential.flux,Potential.act,hx]

theorem rate_split (A : Potential d) (hr : RegularSlice (r t) (g t) c C)
    (κ : KernelDistribution d) (F : Cell d → E) (e : Fin d → E) (σ : ℝ)
    (hψ : PeriodicTest ψ) :
    referenceRate A κ F r e σ ψ t = referenceRate 0 κ F r e σ ψ t -
      ∑ j, ∫ x, A.flux 0 g t j x * cellPartial j ψ x ∂torusVolume d := by
  rw [rate_at A hr.toTorusW11,rate_at 0 hr.toTorusW11,sub_sub,← sum_add_distrib]
  refine congrArg (_ - ·) (sum_congr rfl fun j _ => ?_)
  have hv : Integrable (A.flux 0 g t j) (torusVolume d) :=
    Integrable.of_bound (A.act_measurable hr.measurable 0 j).aestronglyMeasurable
      (A.limitBound 0 C) (ae_of_all _ (A.act_bound hr.bound 0 j))
  have hz : (0 : Potential d).flux σ g t j = fun x => σ * g t j x := by
    have he (k : Fin d) (x : Cell d) : (0 : Potential d).coeff j k x = 0 := rfl
    funext x
    simp only [Potential.flux,Potential.act,he,zero_mul,sum_const_zero,add_zero]
  rw [hz,← integral_add ((hψ.partial j).integrable_mul_right ((hr.integrable_grad j).const_mul σ))
    ((hψ.partial j).integrable_mul_right hv)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Potential.flux,Potential.act,zero_mul,zero_add,add_mul]

theorem tangent_reference (hr : W1Reference r T c B C) (hT : 0 ≤ T)
    (hs : ∀ t, RegularSlice (r t) (g t) c C)
    (ht : ∀ t ψ, PeriodicTest ψ →
      (∑ j, ∫ x, A.flux 0 g t j x * cellPartial j ψ x ∂torusVolume d) = 0) :
    ReferenceEquation A κ F r e σ T ↔ CompactFluxEquation κ F r e σ T := by
  rw [← zero_reference_iff hr hT]
  have he (φ : ℝ × Cell d → ℝ) (hφ : Test φ) (s : ℝ) :
      referenceRate A κ F r e σ (fun x => φ (s,x)) s =
        referenceRate 0 κ F r e σ (fun x => φ (s,x)) s := by
    rw [rate_split A (hs s) κ F e σ (hφ.slice s),ht s _ (hφ.slice s),sub_zero]
  constructor
  · intro h φ hd hp hc
    simp_rw [← he φ ⟨hd,hp⟩]
    exact h φ hd hp hc
  intro h φ hd hp hc
  simp_rw [he φ ⟨hd,hp⟩]
  exact h φ hd hp hc

end Skew

end

end JabinWang
