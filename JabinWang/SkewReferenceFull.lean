import JabinWang.SkewReferenceTrace
import JabinWang.SingularFull

/-!
# Moving reference observables on the closed time interval
-/

namespace JabinWang

open MeasureTheory Filter Inviscid SingularFlow
open Set (Icc Ioc Ico Ioo)
open Finset
open scoped ContDiff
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

variable {A : Potential d} {φ : ℝ × Cell d → ℝ} {η : ℝ → ℝ}
  {K θ ξ β : ℝ}

def movingRate (A : Potential d) (κ : KernelDistribution d) (F : Cell d → E)
    (e : Fin d → E) (p : ℝ × Cell d → ℝ) (σ : ℝ) (φ : ℝ × Cell d → ℝ) (s : ℝ) :=
  referenceRate A κ F (Function.curry p) e σ (fun x => φ (s,x)) s

/-- Both endpoint values are tested, without restricting the terminal test. -/
def FullReference (A : Potential d) (κ : KernelDistribution d) (F : Cell d → E)
    (v : ℝ → Cell d → ℝ) (e : Fin d → E) (σ T : ℝ) : Prop :=
  let p := Function.uncurry v
  ∀ φ, ContDiff ℝ ∞ φ → SpacePeriodic φ → IntegralBalance (observe p φ)
    (fun s => observe p (testTime φ) s + movingRate A κ F e p σ φ s) T

theorem movingRate_integrable (A : Potential d) (hp : SelectedDensity r p T c B C)
    (hC : 0 ≤ C) (hT : 0 ≤ T) (he : Orthonormal ℝ e) (hF : BoundedDivergence F f e)
    (hk : NegSobolev κ) (hφ : ContDiff ℝ ∞ φ) (σ : ℝ) :
    IntervalIntegrable (movingRate A κ F e p σ φ) volume 0 T := by
  have hr := selected_reference hp hC
  refine (moving_integrable hp hC hT he hF hk hφ 0).sub
    (g := fun s => ∑ j, ∫ x, A.flux σ (canonicalGrad (Function.curry p)) s j x *
      cellPartial j (fun y => φ (s,y)) x ∂torusVolume d) ?_
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
  exact integrable_finset_sum univ fun j _ =>
    (((canonical_top A hr σ j).integrable le_top).mul_of_top_left
      (slab_top (smooth_cell_partial hφ j).continuous T)).integral_prod_left

theorem ReferenceEquation.moving_balance (hp : Continuous p) (hT : 0 ≤ T)
    (hφ : ContDiff ℝ ∞ φ) (hper : SpacePeriodic φ)
    (h : ReferenceEquation A κ F (Function.curry p) e σ T)
    (hi : IntervalIntegrable (movingRate A κ F e p σ φ) volume 0 T) :
    InteriorBalance (observe p φ)
      (fun s => observe p (testTime φ) s + movingRate A κ F e p σ φ s) T := by
  intro η hη
  have he := h (fun z => φ z * η z.1) (hφ.mul (hη.smooth.comp contDiff_fst))
    (fun b z => by simp only [Prod.fst_add, add_zero, hper b z]) (hη.product φ)
  have ht : IntervalIntegrable (observe p (testTime φ)) volume 0 T :=
    (observe_continuous hp (testTime_continuous hφ) T).intervalIntegrable_of_Icc hT
  have hu : IntervalIntegrable (observe p φ) volume 0 T :=
    (observe_continuous hp hφ.continuous T).intervalIntegrable_of_Icc hT
  have hc := hη.smooth.continuous_deriv (by simp)
  have hd := hc.intervalIntegrable (μ := volume) 0 T
  have hv := hη.smooth.continuous.continuousOn (s := Set.uIcc 0 T)
  change (∫ s in (0 : ℝ)..T, observe p (testTime (fun z => φ z * η z.1)) s) +
    (∫ x, p (0,x) * (φ (0,x) * η 0) ∂torusVolume d) =
    -(∫ s in (0 : ℝ)..T, referenceRate A κ F (Function.curry p) e σ
      (fun x => φ (s,x) * η s) s) at he
  simp only [time_product hp hφ hη.smooth, ← mul_assoc, integral_mul_const,
    rate_mul (periodic_slice hφ hper _)] at he
  rw [intervalIntegral.integral_add (ht.mul_continuousOn hv) (hu.mul_continuousOn hc.continuousOn)] at he
  simp only [sub_mul, add_mul]
  rw [intervalIntegral.integral_sub (hu.mul_continuousOn hc.continuousOn) (hd.const_mul _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hη.smooth.differentiable (by simp) x)
      hd, hη.terminal, intervalIntegral.integral_add (ht.mul_continuousOn hv) (hi.mul_continuousOn hv)]
  unfold observe movingRate at *
  linarith only [he]

theorem ReferenceEquation.full (hp : SelectedDensity r p T c B C) (hC : 0 ≤ C)
    (hT : 0 < T) (he : Orthonormal ℝ e) (hF : BoundedDivergence F f e)
    (hk : NegSobolev κ) (h : ReferenceEquation A κ F (Function.curry p) e σ T) :
    FullReference A κ F (Function.curry p) e σ T := by
  intro φ hφ hper
  have hi := movingRate_integrable A hp hC hT.le he hF hk hφ σ
  have ha := ReferenceEquation.moving_balance hp.continuous hT.le hφ hper h hi
  have hc := observe_continuous hp.continuous hφ.continuous T
  have hu : IntervalIntegrable (observe p (testTime φ)) volume 0 T :=
    (observe_continuous hp.continuous (testTime_continuous hφ) T).intervalIntegrable_of_Icc hT.le
  have hw := hu.add hi
  have hl := (interior_time_balance ha hT.le (hc.intervalIntegrable_of_Icc hT.le) hw).endpoints hT.le
  have hv := intervalIntegral.continuousOn_primitive_interval' hw Set.left_mem_uIcc
  rw [Set.uIcc_of_le hT.le] at hv
  exact ⟨hw, fun _ hs => Measure.eqOn_Icc_of_ae_eq volume hT.ne hl
    (hc.sub continuousOn_const) hv hs⟩

end Skew

end

end JabinWang
