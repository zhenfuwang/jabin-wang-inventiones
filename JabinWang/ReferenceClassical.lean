import JabinWang.GradientAttained

/-!
# Jointly continuous spatial derivatives of the solution of the compact flux equation
-/

namespace JabinWang

open MeasureTheory Filter Set SobolevTrace
open scoped ENNReal Topology RealInnerProductSpace

variable {d : ℕ} {p : ℝ≥0∞} {M L T c s : ℝ} {v r : ℝ → Cell d → ℝ}
  {u w : Cell d → ℝ}

variable {j : Fin d}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {κ : KernelDistribution d} {F : Cell d → E} {σ : ℝ}
  {N : ℕ} {ρ : ℝ → (Fin N → Cell d) → ℝ} {f : Cell d → ℝ} {τ : ℝ}

/-- A reference with continuous spatial first derivatives on the closed
slab. The classical derivatives agree everywhere with the integral
representatives defined from the weak derivatives. -/
structure ClassicalReference (r v : ℝ → Cell d → ℝ) (T c : ℝ) : Prop
    extends ClosedSobolevReference r v T c where
  differential : ContinuousOn (fun z : ℝ × Cell d => fderiv ℝ (v z.1) z.2) (Icc 0 T ×ˢ univ)
  slices : ∀ s ∈ Icc 0 T, ContDiff ℝ 1 (v s)
  partials : ∀ s ∈ Icc 0 T, ∀ j, cellPartial j (v s) = canonicalGrad v s j

theorem ClosedSobolevReference.classical (h : ClosedSobolevReference r v T c) :
    ClassicalReference r v T c := by
  obtain ⟨M,hM,hb⟩ := ContinuousGradient.at_dimension h
  obtain ⟨hd,hs⟩ := ContinuousGradient.classical h.toTraceReference hM hb
  exact ⟨h,hd,fun t ht => (hs t ht).1,fun t ht => (hs t ht).2⟩

/-- The Euclidean size of the classical gradient in the coordinate frame. -/
noncomputable def classicalLength (u : Cell d → ℝ) := vectorLength (fun j => cellPartial j u)

theorem ClassicalReference.gradient_attained (h : ClassicalReference r v T c) (hT : 0 < T) :
    ∃ s ∈ Icc 0 T, ∃ x ∈ Icc (0 : Cell d) 1,
      gradientMaximum r T = ENNReal.ofReal (classicalLength (v s) x) ∧
      ∀ t ∈ Icc 0 T, ∀ y, classicalLength (v t) y ≤ classicalLength (v s) x := by
  have he (t) (ht : t ∈ Icc 0 T) :
      classicalLength (v t) = vectorLength (canonicalGrad v t) :=
    congrArg vectorLength (funext (h.partials t ht))
  obtain ⟨t,ht,x,hx,hg,hm⟩ := ContinuousGradient.attained h.toClosedSobolevReference hT
  refine ⟨t,ht,x,hx,?_,fun s hs y => ?_⟩
  · rwa [he t ht]
  · rw [he s hs,he t ht]
    exact hm s hs y

theorem reference_classical (hT : 0 < T) (hc : 0 < c)
    (he : Orthonormal ℝ e) (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (hr : TorusReference r T c)
    (heq : CompactFluxEquation κ F r e σ T) :
    ∃ v, ClassicalReference r v T c ∧ SpaceTimeFluxEquation κ F v e σ T := by
  obtain ⟨v,h,hv⟩ := reference_sobolev_closed hT hc he hk hd hF hr heq
  exact ⟨v,h.classical,hv⟩

end JabinWang
