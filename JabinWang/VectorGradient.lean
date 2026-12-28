import JabinWang.InteractionNorms
import JabinWang.ComparisonSize
import JabinWang.SingularFlux
import JabinWang.SingularSobolev

/-!
# Euclidean gradient control with no extra regularity assumption
-/

namespace JabinWang

open MeasureTheory Filter FirstOrder
open Finset
open scoped RealInnerProductSpace ENNReal Topology

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {u w : Fin N → ℝ × (Fin N → Cell d) → E}
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {i l : Fin N}
  {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ}
  {U L : Fin d → Cell d → ℝ} {K B G c M β s T : ℝ}
  {b ψ r : Cell d → ℝ} {g : Fin d → Cell d → ℝ}
  {D : InteractionFields (Cell d) d} {f : Cell d → ℝ} {A C J : ℝ}
  {μ : Measure (ℝ × (Fin N → Cell d))} [IsProbabilityMeasure μ]

open Set (Icc)
open Inviscid RoughReference
variable {v p : ℝ → Cell d → ℝ} {F : Cell d → E} {σ τ R H : ℝ}

/-- The actual essential Euclidean bound, first in space and then in time. -/
noncomputable def gradientMaximum (v : ℝ → Cell d → ℝ) (T : ℝ) : ℝ≥0∞ :=
  essSup (fun t => eLpNorm (vectorLength (canonicalGrad v t)) ∞ (torusVolume d))
    (volume.restrict (Icc 0 T))

theorem gradientMaximum_le_iff (hG : 0 ≤ G)
    (hm : Measurable (Function.uncurry v)) :
    gradientMaximum v T ≤ ENNReal.ofReal G ↔
      ∀ᵐ t ∂volume.restrict (Icc 0 T), GradientSize (canonicalGrad v t) G := by
  constructor
  · intro h
    have hb : ∀ᵐ t ∂volume.restrict (Icc 0 T),
        eLpNorm (vectorLength (canonicalGrad v t)) ∞ (torusVolume d) ≤ ENNReal.ofReal G :=
      (ENNReal.ae_le_essSup _).mono fun _ ht => ht.trans h
    filter_upwards [hb] with t ht
    have hm' : Measurable (vectorLength (canonicalGrad v t)) := by
      unfold vectorLength
      apply Measurable.sqrt
      exact Finset.measurable_sum _ fun j _ =>
        ((canonicalGrad_measurable hm j).comp measurable_prodMk_left).pow_const _
    have hg : MemLp (vectorLength (canonicalGrad v t)) ∞ (torusVolume d) :=
      ⟨hm'.aestronglyMeasurable,ht.trans_lt ENNReal.ofReal_lt_top⟩
    exact ⟨hG,(gradientSize_of_mem hg).bound.mono fun _ hx =>
      hx.trans (pow_le_pow_left₀ ENNReal.toReal_nonneg
        (ENNReal.toReal_le_of_le_ofReal hG ht) 2)⟩
  · intro h
    refine essSup_le_of_ae_le _ (h.mono fun t ht => ?_)
    have hv : ∀ᵐ x ∂torusVolume d, ‖vectorLength (canonicalGrad v t) x‖ ≤ G := by
      filter_upwards [ht.bound] with x hx
      rw [Real.norm_eq_abs]
      exact le_of_sq_le_sq (by rw [sq_abs,vectorLength_sq]; exact hx) hG
    simpa using eLpNorm_le_of_ae_bound (p := ∞) hv

theorem Inviscid.W1Reference.gradientMaximum_le (h : W1Reference v T c B C) :
    gradientMaximum v T ≤ ENNReal.ofReal (Real.sqrt d * FirstOrder.size v T) := by
  have hg : 0 ≤ FirstOrder.size v T := firstOrderSize_nonneg _ _ _
  refine (gradientMaximum_le_iff (by positivity) h.measurable).mpr ?_
  filter_upwards [intrinsic h] with t ht
  exact GradientSize.of_components hg fun j => ht.mono fun _ hx => hx.2 j

theorem Inviscid.W1Reference.gradientMaximum_bound (h : W1Reference v T c B C) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      GradientSize (canonicalGrad v t) (gradientMaximum v T).toReal := by
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h.gradientMaximum_le
  exact (gradientMaximum_le_iff ENNReal.toReal_nonneg h.measurable).mp
    (ENNReal.ofReal_toReal hf).symm.le
end JabinWang
