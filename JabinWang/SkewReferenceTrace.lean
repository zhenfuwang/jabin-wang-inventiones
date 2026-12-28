import JabinWang.SkewReferenceFlux

/-!
# Selection of a continuous reference and invariance of the weak equation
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

theorem ReferenceEquation.interior (hr : W1Reference r T c B C) (hT : 0 ≤ T)
    (h : ReferenceEquation A κ F r e σ T) : InteriorReference A κ F r e σ T := by
  intro φ hφ η hη
  have hi := hr.pairing hT hφ
  have he := h (fun z => φ z.2 * η z.1)
    ((hφ.1.comp contDiff_snd).mul (hη.smooth.comp contDiff_fst))
    (fun b z => by simp only [Prod.snd_add, Prod.fst_add, add_zero, hφ.2 b z.2])
    (hη.product (fun z => φ z.2))
  have hc := hη.smooth.continuous_deriv (by simp)
  have hd := hc.intervalIntegrable (μ := volume) 0 T
  simp only [deriv_const_mul_field, ← mul_assoc, integral_mul_const, rate_mul hφ] at he
  simp only [sub_mul]
  unfold cellObservation at hi ⊢
  rw [intervalIntegral.integral_sub (hi.mul_continuousOn hc.continuousOn) (hd.const_mul _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hη.smooth.differentiable (by simp) x)
      hd, hη.terminal, zero_sub, mul_neg, sub_neg_eq_add]
  exact he

theorem InteriorReference.mass (hr : W1Reference r T c B C) (hT : 0 ≤ T)
    (h : InteriorReference A κ F r e σ T) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), (∫ x, r t x ∂torusVolume d) = 1 := by
  have hψ : PeriodicTest (fun _ : Cell d => (1 : ℝ)) := ⟨contDiff_const, fun _ _ => rfl⟩
  have hc (j : Fin d) (a : ℝ) : cellPartial j (fun _ : Cell d => a) = fun _ => 0 := by
    funext x
    simp [cellPartial]
  have hf : referenceRate A κ F r e σ (fun _ => 1) = fun _ => 0 := by
    funext s
    simp [referenceRate,SingularFlow.flux,cellFluxAction,hc]
  have hu : InteriorBalance (cellObservation r (fun _ => 1)) (referenceRate A κ F r e σ (fun _ => 1)) T :=
    h _ hψ
  rw [hf] at hu
  have ha := (interior_time_balance hu hT (hr.pairing hT hψ) intervalIntegrable_const).endpoints hT
  simpa [cellObservation, hr.initial, sub_eq_zero] using ha

theorem InteriorReference.on_cover (hr : W1Reference r T c B C) (hT : 0 ≤ T) (he : Orthonormal ℝ e)
    (hF : BoundedDivergence F f e) (hk : NegSobolev κ) (h : InteriorReference A κ F r e σ T) :
    SpatialTestBalance r T := by
  intro φ hφ hs
  have hu := periodized_smooth hφ hs
  have hi := hr.pairing hT hu
  have hw := rate_integrable A hr hT he hF hk hu σ
  have hb := interior_time_balance (h _ hu) hT hi hw
  refine ⟨_, transfer_time_balance hT hb
    (periodized_pairing hφ hs _ hr.periodic (integrable_of_integral_eq_one hr.initial)) ?_⟩
  filter_upwards [hr.spatial] with q hq
  exact periodized_pairing hφ hs _ hq.periodic hq.integrable

theorem rate_congr (h : v s =ᵐ[volume] r s) (A : Potential d) (κ : KernelDistribution d)
    (F : Cell d → E) (e : Fin d → E) (σ : ℝ) (ψ : Cell d → ℝ) :
    referenceRate A κ F v e σ ψ s = referenceRate A κ F r e σ ψ s := by
  have hv : torusVelocity κ F v e s = torusVelocity κ F r e s := by
    funext j x
    simp only [torusVelocity,kernelConvolution_congr κ h]
  unfold referenceRate SingularFlow.flux Potential.flux
  rw [canonicalGrad_congr h,hv]
  refine congrArg (· - _) (sum_congr rfl fun j _ => congrArg₂ (· + ·) (integral_congr_ae ?_)
    (by simp))
  filter_upwards [ae_restrict_of_ae h] with x hx
  rw [hx]

/-- The complete compact test identity is unchanged by modifying a
density on a space-time null set while preserving its initial trace. -/
theorem ReferenceEquation.transfer (hT : 0 ≤ T) (hs : SelectedDensity r p T c B C)
    (h : ReferenceEquation A κ F r e σ T) :
    ReferenceEquation A κ F (Function.curry p) e σ T := by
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
    exact (rate_congr (r := r) (v := Function.curry p) hq A κ F e σ (fun x => φ (t,x))).symm

/-- The selected density is independent of the particle system. -/
theorem ReferenceEquation.select (hr : W1Reference r T c B C) (hT : 0 < T)
    (he : Orthonormal ℝ e) (hF : BoundedDivergence F f e) (hk : NegSobolev κ)
    (h : ReferenceEquation A κ F r e σ T) :
    ∃ p, SelectedDensity r p T c B (d*C) ∧ ReferenceEquation A κ F (Function.curry p) e σ T := by
  have hi := h.interior hr hT.le
  obtain ⟨p,hp⟩ := hr.select_of_balance hT (hi.on_cover hr hT.le he hF hk) (hi.mass hr hT.le)
  exact ⟨p,hp,h.transfer hT.le hp⟩

end Skew

end

end JabinWang
