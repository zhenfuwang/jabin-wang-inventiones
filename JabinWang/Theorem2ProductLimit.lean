import JabinWang.InviscidProductFamily
import JabinWang.Theorem2Closed

/-!
# The combined mean field and vanishing viscosity limit under Theorem 2
-/

namespace JabinWang

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {d N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {T t σ τ c b : ℝ} {r u s v : ℝ → Cell d → ℝ} {κ : KernelDistribution d}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {P Q : Set ℝ}
  {ρ q : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ} {ν : ℕ → ℝ}

open Inviscid

variable {K : Fin d → Cell d → ℝ} {D : Cell d → ℝ}
  {A L M U G R M' U' G' J J' B B' C C' : ℝ}

/-- The constant and the reference representative are fixed before
choosing the particle viscosities, sample sizes, or marginal orders. -/
def Inviscid.ProductApproximation (r u : ℝ → Cell d → ℝ) (e : Fin d → E)
    (F : Cell d → E) (f : Cell d → ℝ) (K : Fin d → Cell d → ℝ)
    (D : Cell d → ℝ) (A L σ T C : ℝ) : Prop :=
  0 < C ∧ ∀ ν : ℕ → ℝ, (∀ N, 0 < N → 0 < ν N) → Tendsto ν atTop (𝓝 σ) →
    ∃ (ρ : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ)
      (w : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell d) → E),
      (∀ N, 0 < N → ProductFlow (ρ N) (w N) e F f K D A L (ν N) T (r 0) ∧
        ProductEstimates (ρ N) u T C (errorScale N σ (ν N))) ∧
      Tendsto (fun N => intervalKL (ρ N) u T) atTop (𝓝 0) ∧
      Tendsto (fun N => intervalEmpiricalRisk (ρ N) u T) atTop (𝓝 0) ∧
      ∀ m : ℕ → ℕ, (∀ᶠ N in atTop, 0 < m N) →
        Tendsto (fun N => (m N : ℝ) * errorScale N σ (ν N)) atTop (𝓝 0) →
        Tendsto (fun N => intervalMarginalError (m N) (ρ N) u T) atTop (𝓝 0)

theorem Inviscid.ClosedFamily.approximation (e : OrthonormalBasis (Fin d) ℝ E)
    (hu : ClosedFamily r u e F f K D A L c M U G σ T) (hd : 0 < d) (hT : 0 < T)
    (hM : 0 ≤ M) (hF : BoundedDivergence F f e) (hb : MemLp F ∞ (torusVolume d))
    (hk : EssentialKernel K D A L) :
    ProductApproximation r u e F f K D A L σ T (uniformConstant M (A + L) T) :=
  ⟨uniformConstant_pos hM (add_nonneg hk.nonneg hk.div_nonneg) hT.le,
    fun _ => hu.product_limit e hd hT hM hF hb hk⟩

theorem theorem2_product_limit (e : OrthonormalBasis (Fin d) ℝ E)
    (hd : 0 < d) (hT : 0 < T) (hσ : 0 ≤ σ) (hJ : 0 ≤ J) (hM : 0 ≤ M)
    (hF : BoundedDivergence F f e) (hb : MemLp F ∞ (torusVolume d))
    (hk : EssentialKernel K D A L) (hr : W1Reference r T 0 B C)
    (heq : FunctionFluxEquation K F r e σ T)
    (hlog : ∀ᵐ t ∂volume.restrict (Icc 0 T), W1Slice (fun x => Real.log (r t x)) J J)
    (hs : ∀ᵐ t ∂volume.restrict (Icc 0 T), LogHessianSlice (r t) M) :
    ∃ u, ReferenceVersion r u T (Real.exp (-J)) ∧ FunctionFluxEquation K F u e σ T ∧
      ProductApproximation r u e F f K D A L σ T
        (uniformConstant (theorem2Constant d B J M (divergenceSize f) σ T) (A + L) T) := by
  obtain ⟨u,hu⟩ := theorem2_closed e hd hT hσ hJ hM hF hk hr heq hlog hs
  exact ⟨u,hu.reference,hu.equation,hu.approximation e hd hT
    (theorem2Constant_pos d hJ hM ENNReal.toReal_nonneg hσ hT.le B).le hF hb hk⟩

theorem Inviscid.W1Reference.lower_le_upper (hr : W1Reference r T c B C)
    (hT : 0 < T) : c ≤ B := by
  haveI : NeZero (volume.restrict (Icc 0 T)) :=
    ⟨mt Measure.restrict_eq_zero.mp (by
      rw [Real.volume_Icc,sub_zero]
      exact (ENNReal.ofReal_pos.mpr hT).ne')⟩
  obtain ⟨t,hl,ht⟩ := (hr.lower.and hr.spatial).exists
  obtain ⟨x,hx,hy⟩ := (hl.and ht.bounded).exists
  exact hx.trans ((le_abs_self _).trans hy)

/-- The bounded velocity class needs only first derivatives of a
reference with a positive lower bound. -/
theorem theorem2_bounded_product_limit (e : OrthonormalBasis (Fin d) ℝ E)
    (hd : 0 < d) (hT : 0 < T) (hσ : 0 ≤ σ) (hc : 0 < c)
    (hF : BoundedDivergence F f e) (hb : MemLp F ∞ (torusVolume d))
    (hk : EssentialKernel K D A L) (hv : ∀ j, ∀ᵐ x ∂torusVolume d, |K j x| ≤ A)
    (hr : W1Reference r T c B C) (heq : FunctionFluxEquation K F r e σ T) :
    ∃ u, ReferenceVersion r u T c ∧ FunctionFluxEquation K F u e σ T ∧
      ProductApproximation r u e F f K D A L σ T
        (uniformConstant (firstOrderConstant d c B (d * C) (d * (d * C / c))
          (divergenceSize f) σ T) (A + L) T) := by
  obtain ⟨u,hu⟩ := theorem2_bounded_closed e hd hT hσ hc hF hk hv hr heq
  have hC := hr.gradient_nonneg
  have hh : 0 ≤ (d : ℝ) * (d * C / c) := by positivity
  exact ⟨u,hu.reference,hu.equation,hu.approximation e hd hT
    (firstOrderConstant_nonneg d hc (hr.lower_le_upper hT) hh hT.le hσ
      ENNReal.toReal_nonneg _) hF hb hk⟩

end JabinWang
