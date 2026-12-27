import JabinWang.SingularMoving
import JabinWang.IntegralBalance

/-!
# Full time traces in the reference conservation law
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

  {φ : ℝ × Cell d → ℝ}
/-- Unlike the compact test equation, this identity also sees the
terminal law, with no vanishing condition on the test function. -/
theorem moving_trace (hp : SelectedDensity r p T c B C) (hC : 0 ≤ C)
    (hT : 0 < T) (he : Orthonormal ℝ e) (hF : BoundedDivergence F f e)
    (hk : NegSobolev κ) (h : CompactFluxEquation κ F (Function.curry p) e σ T)
    (hφ : ContDiff ℝ ∞ φ) (hper : SpacePeriodic φ) :
    IntegralBalance (observe p φ)
      (fun a => observe p (testTime φ) a + movingFlux κ F e p σ φ a) T := by
  have hi := moving_integrable hp hC hT.le he hF hk hφ σ
  have ha := moving_balance hp.continuous hT.le hφ hper h hi
  have hc := observe_continuous hp.continuous hφ.continuous T
  have hu : IntervalIntegrable (observe p (testTime φ)) volume 0 T :=
    (observe_continuous hp.continuous (testTime_continuous hφ) T).intervalIntegrable_of_Icc hT.le
  have hw := hu.add hi
  have hl := (interior_time_balance ha hT.le (hc.intervalIntegrable_of_Icc hT.le) hw).endpoints hT.le
  have hv := intervalIntegral.continuousOn_primitive_interval' hw Set.left_mem_uIcc
  rw [Set.uIcc_of_le hT.le] at hv
  exact ⟨hw, fun _ hs => Measure.eqOn_Icc_of_ae_eq volume hT.ne hl
    (hc.sub continuousOn_const) hv hs⟩

theorem space_time (hp : SelectedDensity r p T c B C) (hC : 0 ≤ C)
    (hT : 0 < T) (he : Orthonormal ℝ e) (hF : BoundedDivergence F f e)
    (hk : NegSobolev κ) (h : CompactFluxEquation κ F (Function.curry p) e σ T) :
    SpaceTimeFluxEquation κ F (Function.curry p) e σ T := by
  intro φ hφ hper hend
  have hb := (moving_trace hp hC hT he hF hk h hφ hper).increment T (Set.right_mem_Icc.mpr hT.le)
  have hi := moving_integrable hp hC hT.le he hF hk hφ σ
  have hu : IntervalIntegrable (observe p (testTime φ)) volume 0 T :=
    (observe_continuous hp.continuous (testTime_continuous hφ) T).intervalIntegrable_of_Icc hT.le
  have hz : observe p φ T = 0 := by simp only [observe, hend, mul_zero, integral_zero]
  rw [intervalIntegral.integral_add hu hi, hz] at hb
  change (∫ s in (0 : ℝ)..T, observe p (testTime φ) s) + observe p φ 0 =
    -(∫ s in (0 : ℝ)..T, movingFlux κ F e p σ φ s)
  linarith only [hb]

theorem full_reference (hr : W1Reference r T c B C) (hT : 0 < T)
    (he : Orthonormal ℝ e) (hF : BoundedDivergence F f e)
    (hk : NegSobolev κ) (h : CompactFluxEquation κ F r e σ T) :
    ∃ p, SelectedDensity r p T c B (d*C) ∧
      SpaceTimeFluxEquation κ F (Function.curry p) e σ T := by
  obtain ⟨p, hp, hu⟩ := select hr hT he hF hk h
  exact ⟨p, hp, space_time hp (mul_nonneg (Nat.cast_nonneg d) hr.gradient_nonneg)
    hT he hF hk hu⟩

end SingularFlow

end JabinWang
