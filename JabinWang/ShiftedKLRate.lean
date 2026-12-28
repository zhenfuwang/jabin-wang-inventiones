import JabinWang.ShiftedKL
import JabinWang.FirstOrderPolynomial

/-!
# Monotonicity of the shifted entropy estimate in the coefficient
-/

namespace JabinWang
open MeasureTheory Set Inviscid

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f D : Cell d → ℝ} {K : Fin d → Cell d → ℝ}
  {r : ℝ → Cell d → ℝ} {c B C A L G M σ τ T : ℝ}
  {e : Fin d → E}

open scoped ENNReal
open FirstOrder

variable {ρ : ℝ → (Fin N → Cell d) → ℝ} {κ : KernelDistribution d} {β : ℝ}

theorem shiftedKLUpper_mono {s X Y : ℝ} (hs : 0 ≤ s) (h : X ≤ Y) :
    shiftedKLUpper ρ r κ σ τ X s ≤ shiftedKLUpper ρ r κ σ τ Y s := by
  have hk := frobeniusKernelNorm_nonneg κ
  unfold shiftedKLUpper
  dsimp only
  gcongr

theorem ShiftedKL.mono {m n : ℝ → ℝ} (h : ShiftedKL ρ r e F f κ σ τ T c m)
    (hle : ∀ β, 0 < β → β ≤ τ → m β ≤ n β) :
    ShiftedKL ρ r e F f κ σ τ T c n := by
  obtain ⟨v,q,hv,hq,hsol,h0,hm,hb,he⟩ := h
  exact ⟨v,q,hv,hq,hsol,h0,hm,fun β hβ ht s hs => (hb β hβ ht s hs).trans
    (shiftedKLUpper_mono hs.1 (hle β hβ ht)),he⟩

theorem Inviscid.W1Reference.gradient_bound (hr : W1Reference r T c B C) :
    (gradientMaximum r T).toReal ≤ Real.sqrt d * C := by
  have hC := hr.gradient_nonneg
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  apply (gradientMaximum_le_iff (by positivity) hr.measurable).mpr
  filter_upwards [hr.spatial] with t ht
  obtain ⟨g,hw,hg⟩ := ht.gradient
  apply GradientSize.of_components hC
  intro j
  have he : canonicalGrad r t j =ᵐ[torusVolume d] g j :=
    ae_restrict_of_ae (SingularFlow.canonical_gradient hw j)
  filter_upwards [he,hg j] with x hx hb
  rwa [hx]

end JabinWang
