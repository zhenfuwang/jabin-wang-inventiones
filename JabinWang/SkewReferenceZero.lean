import JabinWang.SkewReferenceTrace

/-!
# Consistency of the compact reference equation at zero skew potential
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

theorem zero_rate (hr : W1Slice (r t) B C) (hψ : PeriodicTest ψ)
    (κ : KernelDistribution d) (F : Cell d → E) (e : Fin d → E) (σ : ℝ) :
    referenceRate 0 κ F r e σ ψ t =
      cellFluxAction (r t) (torusVelocity κ F r e t) σ ψ := by
  obtain ⟨V,hV,_⟩ := hr.gradient
  have hv (j) : (∫ x, (0 : Potential d).flux σ (canonicalGrad r) t j x *
      cellPartial j ψ x ∂torusVolume d) =
      -(σ * ∫ x, r t x * cellPartial j (cellPartial j ψ) x ∂torusVolume d) := by
    have he := hV.weak j _ (hψ.partial j)
    rw [← mul_neg,← he,← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (canonical_gradient hV j)] with x hx
    have hz (k) : (0 : Potential d).coeff j k x = 0 := rfl
    simp only [Potential.flux,Potential.act,hz,zero_mul,sum_const_zero,add_zero,hx,mul_assoc]
  simp only [referenceRate,SingularFlow.flux,cellFluxAction,hv,sum_neg_distrib,zero_mul,add_zero,
    sum_add_distrib,sub_neg_eq_add]

theorem zero_reference_iff (hr : W1Reference r T c B C) (hT : 0 ≤ T) :
    ReferenceEquation 0 κ F r e σ T ↔ CompactFluxEquation κ F r e σ T := by
  have he (φ : ℝ × Cell d → ℝ) (hφ : Test φ) :
      (∫ t in (0:ℝ)..T, referenceRate 0 κ F r e σ (fun x => φ (t,x)) t) =
        ∫ t in (0:ℝ)..T, cellFluxAction (r t) (torusVelocity κ F r e t) σ
          (fun x => φ (t,x)) := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [Set.uIoc_of_le hT,restrict_Ioc_eq_restrict_Icc]
    filter_upwards [hr.spatial] with t ht
    exact zero_rate ht (hφ.slice t) κ F e σ
  constructor
  · intro h φ hd hp hc
    unfold FluxTestIdentity
    rw [← he φ ⟨hd,hp⟩]
    exact h φ hd hp hc
  intro h φ hd hp hc
  rw [he φ ⟨hd,hp⟩]
  exact h φ hd hp hc

end Skew

end

end JabinWang
