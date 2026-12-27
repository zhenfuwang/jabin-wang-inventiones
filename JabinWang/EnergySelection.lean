import JabinWang.EnergyEstimate
import JabinWang.InviscidSelected
import JabinWang.KernelRepresentative

/-!
# Stability and uniqueness of the selected solutions without strict positivity
-/

namespace JabinWang
open MeasureTheory Filter Real Finset
open Set (Icc Ioc Ico Ioo)
open scoped ENNReal Topology RealInnerProductSpace

namespace FlowEnergy

open Inviscid

variable {d : ℕ} {s t T σ τ c b B C M L R S B' C' : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {K : Fin d → Cell d → ℝ} {f D : Cell d → ℝ}
  {p q a z : ℝ × Cell d → ℝ} {P Q : ℝ → Fin d → Cell d → ℝ}
  {h : ℕ → ℝ}
  {r v : ℝ → Cell d → ℝ}

theorem energy_eq_zero (hp : RegularDensity p P c B C)
    (hq : RegularDensity q Q b B' C') (t : ℝ) :
    energy p q t = 0 ↔ (fun x => p (t,x)) = fun x => q (t,x) := by
  constructor
  · intro he
    have h := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      (integrable_square hp hq t)).mp he
    have ha : (fun x => p (t,x)) =ᵐ[torusVolume d] fun x => q (t,x) := by
      filter_upwards [h] with x hx
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
    exact Measure.eq_of_ae_eq
      (periodic_ae_eq (hp.slices t).periodic (hq.slices t).periodic ha)
      (hp.slices t).continuous (hq.slices t).continuous
  · intro he
    simp [energy,squareGap,fun x => congrFun he x]

theorem selected_eq (hp : SelectedDensity r p T c B C) (hT : 0 < T)
    (hr : ContinuousOn (Function.uncurry r) (Icc 0 T ×ˢ Set.univ)) :
    Set.EqOn (Function.curry p) r (Icc 0 T) := by
  have he : ∀ᵐ s ∂volume.restrict (Icc 0 T), (fun x => p (s,x)) = r s := by
    filter_upwards [hp.agree,ae_restrict_mem measurableSet_Icc] with s hs hst
    exact Measure.eq_of_ae_eq hs
      (hp.continuous.comp (continuous_const.prodMk continuous_id))
      (hr.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hst,trivial⟩))
  intro t ht
  funext x
  exact Measure.eqOn_Icc_of_ae_eq volume hT.ne (he.mono fun _ hu => congrFun hu x)
    (hp.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    (hr.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hu => ⟨hu,trivial⟩)) ht

theorem selected_gap (hp : SelectedDensity r p T c B C) (hq : SelectedDensity v q T b B' C') :
    energy p q 0 = squareGap (torusVolume d) (r 0) (v 0) := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hp.initial,ae_restrict_of_ae hq.initial] with x hx hy
  exact congrArg (fun y : ℝ => y^2) (congrArg₂ (· - ·) hx hy)

/-- The representatives are fixed before choosing a diffusion mismatch
bound. They solve the original equation on the prescribed interval. -/
structure Comparison (r v : ℝ → Cell d → ℝ) (p q : ℝ × Cell d → ℝ)
    (T c b B C B' C' A τ σ : ℝ) : Prop where
  left : SelectedDensity r p T c B C
  right : SelectedDensity v q T b B' C'
  first : 0 ≤ C
  second : 0 ≤ C'
  bound : ∀ {ε}, DiffusionCost τ σ C C' ε → ∀ t ∈ Icc 0 T,
    energy p q t ≤ upper d A ε t (squareGap (torusVolume d) (r 0) (v 0))

theorem compare (e : OrthonormalBasis (Fin d) ℝ E) (hT : 0 < T)
    (hF : BoundedDivergence F f e) (hk : IntegrableKernel K D)
    (hr : W1Reference r T c B C) (he : FunctionFluxEquation K F r e τ T)
    (hv : W1Reference v T b B' C') (he' : FunctionFluxEquation K F v e σ T) :
    ∃ p q, Comparison r v p q T c b B (d*C) B' (d*C') (growth f K D B B' (d*C')) τ σ ∧
      FunctionFluxEquation K F (Function.curry p) e τ T ∧
      FunctionFluxEquation K F (Function.curry q) e σ T := by
  obtain ⟨p,hp⟩ := hr.select hT e.orthonormal hF hk he
  obtain ⟨q,hq⟩ := hv.select hT e.orthonormal hF hk he'
  have hC := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hr.gradient_nonneg
  have hC' := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hv.gradient_nonneg
  have hu := hp.equation hT.le he
  have hw := hq.equation hT.le he'
  refine ⟨p,q,⟨hp,hq,hC,hC',?_⟩,hu,hw⟩
  intro ε hε t ht
  rw [← selected_gap hp hq]
  exact estimate e (hp.regular hC) (hq.regular hC') hC' hF hk hT hu hw hε ht

namespace Comparison

variable {A ε : ℝ}

theorem raw (h : Comparison r v p q T c b B C B' C' A τ σ)
    (hε : DiffusionCost τ σ C C' ε) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), squareGap (torusVolume d) (r t) (v t) ≤
      upper d A ε t (squareGap (torusVolume d) (r 0) (v 0)) := by
  filter_upwards [h.left.agree,h.right.agree,ae_restrict_mem measurableSet_Icc] with t ht ht' hT
  refine le_trans (le_of_eq ?_) (h.bound hε t hT)
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae ht,ae_restrict_of_ae ht'] with x hx hx'
  exact congrArg (fun y : ℝ => y^2) (congrArg₂ (· - ·) hx.symm hx'.symm)

theorem continuous (h : Comparison r v p q T c b B C B' C' A τ σ) (hT : 0 < T)
    (hr : ContinuousOn (Function.uncurry r) (Icc 0 T ×ˢ Set.univ))
    (hv : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ Set.univ))
    (hε : DiffusionCost τ σ C C' ε) (ht : t ∈ Icc 0 T) :
    squareGap (torusVolume d) (r t) (v t) ≤
      upper d A ε t (squareGap (torusVolume d) (r 0) (v 0)) := by
  convert h.bound hε t ht using 1
  rw [← selected_eq h.left hT hr ht,← selected_eq h.right hT hv ht]
  rfl

theorem unique (h : Comparison r v p q T c b B C B' C' A τ τ)
    (hτ : 0 ≤ τ) (h₀ : r 0 =ᵐ[torusVolume d] v 0) :
    Set.EqOn (Function.curry p) (Function.curry q) (Icc 0 T) := by
  have hz : squareGap (torusVolume d) (r 0) (v 0) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [h₀] with x hx
    simp [hx]
  intro t ht
  apply (energy_eq_zero (h.left.regular h.first) (h.right.regular h.second) t).mp
  refine le_antisymm ?_ (squareGap_nonneg _ _ _)
  simpa [upper,hz] using h.bound (DiffusionCost.same hτ C C') t ht

theorem uniqueness (h : Comparison r v p q T c b B C B' C' A τ τ)
    (hT : 0 < T) (hτ : 0 ≤ τ) (h₀ : r 0 =ᵐ[torusVolume d] v 0) :
    (∀ᵐ t ∂volume.restrict (Icc 0 T), r t =ᵐ[volume] v t) ∧
    (ContinuousOn (Function.uncurry r) (Icc 0 T ×ˢ Set.univ) →
      ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ Set.univ) → Set.EqOn r v (Icc 0 T)) := by
  have he := h.unique hτ h₀
  refine ⟨?_, fun hr hv =>
    (selected_eq h.left hT hr).symm.trans (he.trans (selected_eq h.right hT hv))⟩
  filter_upwards [h.left.agree,h.right.agree,ae_restrict_mem measurableSet_Icc] with t ht ht' ht''
  exact ht.symm.trans ((Filter.EventuallyEq.of_eq (he ht'')).trans ht')

end Comparison

end FlowEnergy

end JabinWang
