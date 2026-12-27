import JabinWang.SingularRate
import JabinWang.SingularTrace

/-!
# Stability and uniqueness without a positive density floor
-/

namespace JabinWang
open MeasureTheory Filter Real Finset
open Set (Icc Ioc Ico Ioo)
open scoped ENNReal Topology RealInnerProductSpace ContDiff

namespace SingularFlow
open Inviscid

variable {d : ℕ} {ι : Type*} {A : CellAction d ι} {κ : KernelDistribution d}
  {s t T τ σ c b B C B' C' M L : ℝ}
  {r v : ℝ → Cell d → ℝ} {ψ : Cell d → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ}
  {p q : ℝ × Cell d → ℝ} {P Q : ℝ → Fin d → Cell d → ℝ}

open FlowEnergy (energy integratedGap gradientGap selected_gap selected_eq energy_eq_zero)

structure Comparison (r v : ℝ → Cell d → ℝ) (p q : ℝ × Cell d → ℝ)
    (κ : KernelDistribution d) (f : Cell d → ℝ) (T c b B C B' C' τ σ : ℝ) : Prop where
  left : SelectedDensity r p T c B C
  right : SelectedDensity v q T b B' C'
  first : 0 ≤ C
  second : 0 ≤ C'
  integrable : IntervalIntegrable (fun t => gradientGap (canonicalGrad r t) (canonicalGrad v t))
    volume 0 T
  bound : ∀ α, 0 < α → α ≤ τ → ∀ t ∈ Icc 0 T,
    energy p q t + 2*(τ-α)*integratedGap (canonicalGrad r) (canonicalGrad v) t ≤
      FlowEnergy.upper d (growth κ f α C B' C') (penalty α τ σ C') t
        (squareGap (torusVolume d) (r 0) (v 0))

theorem of_selected (a : OrthonormalBasis (Fin d) ℝ E) (hT : 0 < T)
    (hF : BoundedDivergence F f a) (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hp : SelectedDensity r p T c B C) (hC : 0 ≤ C)
    (he : CompactFluxEquation κ F (Function.curry p) a τ T)
    (hq : SelectedDensity v q T b B' C') (hC' : 0 ≤ C')
    (he' : CompactFluxEquation κ F (Function.curry q) a σ T) :
    Comparison r v p q κ f T c b B C B' C' τ σ := by
  have hi := selected_interior hp hC hT.le he
  have hi' := selected_interior hq hC' hT.le he'
  refine ⟨hp,hq,hC,hC',integrated_finite hp hC hq hC' hT.le,?_⟩
  intro α hα hτ t ht
  rw [← integrated_eq hp hC hq hC' ht, ← selected_gap hp hq]
  exact estimate a (hp.regular hC) (hq.regular hC') hC hC' hF hk hd hT hi hi' hα hτ ht

theorem compare (a : OrthonormalBasis (Fin d) ℝ E) (hT : 0 < T)
    (hF : BoundedDivergence F f a) (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hr : W1Reference r T c B C) (he : CompactFluxEquation κ F r a τ T)
    (hv : W1Reference v T b B' C') (he' : CompactFluxEquation κ F v a σ T) :
    ∃ p q, Comparison r v p q κ f T c b B (d*C) B' (d*C') τ σ ∧
      CompactFluxEquation κ F (Function.curry p) a τ T ∧
      CompactFluxEquation κ F (Function.curry q) a σ T := by
  obtain ⟨p,hp,hu⟩ := select hr hT a.orthonormal hF hk he
  obtain ⟨q,hq,hw⟩ := select hv hT a.orthonormal hF hk he'
  have hC := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hr.gradient_nonneg
  have hC' := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hv.gradient_nonneg
  exact ⟨p,q,of_selected a hT hF hk hd hp hC hu hq hC' hw,hu,hw⟩

namespace Comparison

variable {α : ℝ}

theorem raw (h : Comparison r v p q κ f T c b B C B' C' τ σ) (hα : 0 < α) (hτ : α ≤ τ) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), squareGap (torusVolume d) (r t) (v t) +
        2*(τ-α)*integratedGap (canonicalGrad r) (canonicalGrad v) t ≤
      FlowEnergy.upper d (growth κ f α C B' C') (penalty α τ σ C') t
        (squareGap (torusVolume d) (r 0) (v 0)) := by
  filter_upwards [h.left.agree,h.right.agree,ae_restrict_mem measurableSet_Icc] with t ht ht' hT
  refine le_trans (add_le_add (le_of_eq ?_) le_rfl) (h.bound α hα hτ t hT)
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae ht,ae_restrict_of_ae ht'] with x hx hx'
  exact congrArg (fun y : ℝ => y^2) (congrArg₂ (· - ·) hx.symm hx'.symm)

theorem continuous (h : Comparison r v p q κ f T c b B C B' C' τ σ) (hT : 0 < T)
    (hr : ContinuousOn (Function.uncurry r) (Icc 0 T ×ˢ Set.univ))
    (hv : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ Set.univ))
    (hα : 0 < α) (hτ : α ≤ τ) (ht : t ∈ Icc 0 T) :
    squareGap (torusVolume d) (r t) (v t) +
        2*(τ-α)*integratedGap (canonicalGrad r) (canonicalGrad v) t ≤
      FlowEnergy.upper d (growth κ f α C B' C') (penalty α τ σ C') t
        (squareGap (torusVolume d) (r 0) (v 0)) := by
  have h' : squareGap (torusVolume d) (r t) (v t) = energy p q t := by
    rw [← selected_eq h.left hT hr ht,← selected_eq h.right hT hv ht]
    rfl
  rw [h']
  exact h.bound α hα hτ t ht

theorem density (h : Comparison r v p q κ f T c b B C B' C' τ σ)
    (hτ : 0 < τ) (ht : t ∈ Icc 0 T) :
    energy p q t ≤ FlowEnergy.upper d (growth κ f τ C B' C') (penalty τ τ σ C') t
      (squareGap (torusVolume d) (r 0) (v 0)) := by
  simpa using h.bound τ hτ le_rfl t ht

theorem unique (h : Comparison r v p q κ f T c b B C B' C' τ τ)
    (hτ : 0 < τ) (h₀ : r 0 =ᵐ[torusVolume d] v 0) :
    Set.EqOn (Function.curry p) (Function.curry q) (Icc 0 T) := by
  have hz : squareGap (torusVolume d) (r 0) (v 0) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [h₀] with x hx
    simp [hx]
  intro t ht
  apply (energy_eq_zero (h.left.regular h.first) (h.right.regular h.second) t).mp
  refine le_antisymm ?_ (squareGap_nonneg _ _ _)
  simpa [FlowEnergy.upper,penalty,hz] using h.density hτ ht

theorem uniqueness (h : Comparison r v p q κ f T c b B C B' C' τ τ)
    (hT : 0 < T) (hτ : 0 < τ) (h₀ : r 0 =ᵐ[torusVolume d] v 0) :
    (∀ᵐ t ∂volume.restrict (Icc 0 T), r t =ᵐ[volume] v t) ∧
    (ContinuousOn (Function.uncurry r) (Icc 0 T ×ˢ Set.univ) →
      ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ Set.univ) → Set.EqOn r v (Icc 0 T)) := by
  have he := h.unique hτ h₀
  refine ⟨?_, fun hr hv =>
    (selected_eq h.left hT hr).symm.trans (he.trans (selected_eq h.right hT hv))⟩
  filter_upwards [h.left.agree,h.right.agree,ae_restrict_mem measurableSet_Icc] with t ht ht' ht''
  exact ht.symm.trans ((Filter.EventuallyEq.of_eq (he ht'')).trans ht')

end Comparison

end SingularFlow

end JabinWang
