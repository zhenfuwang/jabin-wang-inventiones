import JabinWang.SingularConvolution
import JabinWang.ReferenceVersion

/-!
# First order time balances for compact tests with a distributional kernel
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

theorem interior (hr : W1Reference r T c B C) (hT : 0 ≤ T)
    (h : CompactFluxEquation κ F r e σ T) : InteriorFluxEquation κ F r e σ T := by
  intro φ hφ η hη
  have hi := hr.pairing hT hφ
  have he := h (fun z => φ z.2 * η z.1)
    ((hφ.1.comp contDiff_snd).mul (hη.smooth.comp contDiff_fst))
    (fun b z => by simp only [Prod.snd_add, Prod.fst_add, add_zero, hφ.2 b z.2])
    (hη.product (fun z => φ z.2))
  have hc := hη.smooth.continuous_deriv (by simp)
  have hd := hc.intervalIntegrable (μ := volume) 0 T
  unfold FluxTestIdentity at he
  simp only [deriv_const_mul_field, ← mul_assoc, integral_mul_const, flux_mul hφ] at he
  simp only [sub_mul]
  unfold cellObservation at hi
  rw [intervalIntegral.integral_sub (hi.mul_continuousOn hc.continuousOn) (hd.const_mul _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hη.smooth.differentiable (by simp) x)
      hd, hη.terminal, zero_sub, mul_neg, sub_neg_eq_add]
  exact he

theorem mass (hr : W1Reference r T c B C) (hT : 0 ≤ T)
    (h : InteriorFluxEquation κ F r e σ T) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), (∫ x, r t x ∂torusVolume d) = 1 := by
  have hψ : PeriodicTest (fun _ : Cell d => (1 : ℝ)) := ⟨contDiff_const, fun _ _ => rfl⟩
  have hc (j : Fin d) (a : ℝ) : cellPartial j (fun _ : Cell d => a) = fun _ => 0 := by
    funext x
    simp [cellPartial]
  have hf : flux κ F r e σ (fun _ => 1) = fun _ => 0 := by
    funext s
    simp [flux, cellFluxAction, hc]
  have hu : InteriorBalance (cellObservation r (fun _ => 1)) (flux κ F r e σ (fun _ => 1)) T :=
    h _ hψ
  rw [hf] at hu
  have ha := (interior_time_balance hu hT (hr.pairing hT hψ) intervalIntegrable_const).endpoints hT
  simpa [cellObservation, hr.initial, sub_eq_zero] using ha

theorem on_cover (hr : W1Reference r T c B C) (hT : 0 ≤ T) (he : Orthonormal ℝ e)
    (hF : BoundedDivergence F f e) (hk : NegSobolev κ) (h : InteriorFluxEquation κ F r e σ T) :
    SpatialTestBalance r T := by
  intro φ hφ hs
  have hu := periodized_smooth hφ hs
  have hi := hr.pairing hT hu
  have hw := flux_integrable hr hT he hF hk hu σ
  have hb := interior_time_balance (h _ hu) hT hi hw
  refine ⟨_, transfer_time_balance hT hb
    (periodized_pairing hφ hs _ hr.periodic (integrable_of_integral_eq_one hr.initial)) ?_⟩
  filter_upwards [hr.spatial] with q hq
  exact periodized_pairing hφ hs _ hq.periodic hq.integrable

/-- The complete compact test identity is unchanged by modifying a
density on a space-time null set while preserving its initial trace. -/
theorem transfer (hT : 0 ≤ T) (hs : SelectedDensity r p T c B C)
    (h : CompactFluxEquation κ F r e σ T) :
    CompactFluxEquation κ F (Function.curry p) e σ T := by
  intro φ hφ hp ht
  refine Eq.trans ?_ ((h φ hφ hp ht).trans (congrArg Neg.neg ?_))
  · refine congrArg₂ (· + ·) ?_ (integral_congr_ae
      ((show (fun x => p (0,x)) =ᵐ[torusVolume d] r 0 from ae_restrict_of_ae hs.initial).mul
        (ae_eq_refl _)))
    apply intervalIntegral.integral_congr_ae_restrict
    rw [Set.uIoc_of_le hT, restrict_Ioc_eq_restrict_Icc]
    filter_upwards [hs.agree] with t hq
    exact integral_congr_ae ((show (fun x => p (t,x)) =ᵐ[torusVolume d] r t from
      ae_restrict_of_ae hq).mul (ae_eq_refl _))
  · apply intervalIntegral.integral_congr_ae_restrict
    rw [Set.uIoc_of_le hT, restrict_Ioc_eq_restrict_Icc]
    filter_upwards [hs.agree] with t hq
    have hv : torusVelocity κ F (Function.curry p) e t = torusVelocity κ F r e t := by
      funext j x
      have hv' : Function.curry p t =ᵐ[volume] r t := hq
      simp only [torusVelocity,kernelConvolution_congr κ hv']
    rw [hv]
    refine sum_congr rfl fun j _ => congrArg₂ (· + ·) (integral_congr_ae ?_)
      (congrArg (σ * ·) (integral_congr_ae ?_))
    · filter_upwards [ae_restrict_of_ae hq] with x hx
      simp only [Function.curry_apply,hx]
    · filter_upwards [ae_restrict_of_ae hq] with x hx
      simp only [Function.curry_apply,hx]

/-- A continuous representative follows already from one bounded
spatial derivative and the compact weak formulation. No assumption
on the distributional divergence of the kernel is needed for this step. -/
theorem select (hr : W1Reference r T c B C) (hT : 0 < T) (he : Orthonormal ℝ e)
    (hF : BoundedDivergence F f e) (hk : NegSobolev κ)
    (h : CompactFluxEquation κ F r e σ T) :
    ∃ p, SelectedDensity r p T c B (d*C) ∧ CompactFluxEquation κ F (Function.curry p) e σ T := by
  have hi := interior hr hT.le h
  obtain ⟨p,hp⟩ := hr.select_of_balance hT (on_cover hr hT.le he hF hk hi) (mass hr hT.le hi)
  exact ⟨p,hp,transfer hT.le hp h⟩

end SingularFlow

end JabinWang
