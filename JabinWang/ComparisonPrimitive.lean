import JabinWang.ComparisonIdentity

/-!
# A primitive for relative entropy at every essential cluster
-/

namespace JabinWang

open MeasureTheory Set Filter InteractionFields
open scoped ENNReal Topology RealInnerProductSpace

namespace RoughReference

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {u w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {P Q : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s σ τ θ β K G B c M : ℝ}

open Inviscid

variable {p a b : ℝ × Cell d → ℝ} {g : ℝ → Fin d → Cell d → ℝ}
  {R₀ C L J : ℝ} {vₙ : ℕ → ℝ × Cell d → ℝ}
  {gₙ : ℕ → ℝ → Fin d → Cell d → ℝ}

open FirstOrder

variable {μ : Measure (State N d)}
variable {A D I : ℝ → ℝ} {Y : Measure (State N d) → ℝ}

/-- The particle law at any essential cluster gives the same value
of the curve. The only moving observable is the product logarithm. -/
theorem curve_balance (h : ClosedTraces ρ q (fun _ _ => 1) t D)
    (ht : 0 ≤ t) (ha : ContinuousOn A (Icc 0 t)) (hv : TraceReference v t c)
    (hr : HasRate q t Y)
    (hh : ∀ᵐ s ∂volume.restrict (Icc 0 t), curve q A v s - curve q A v 0 =
      Y (particleLaw (jointVolume N d) q s)) :
    IntegralBalance (curve q A v) (fun a => Y (particleSlice q a)) t := by
  refine ⟨hr.integrable t (right_mem_Icc.mpr ht), fun s hs => ?_⟩
  have hc := ((hr.balance ht).ac ht).continuousOn
  rw [uIcc_of_le ht] at hc
  obtain ⟨l, hl, hle, hlim⟩ := h.essential hs
  have he := hle.trans (traceFilter_le t s)
  have ht' : ∀ᶠ u in l, u ∈ Icc 0 t := he self_mem_nhdsWithin
  have hb := hv.log_product_bounded (N := N) hs
  have hx : Tendsto (referencePairing q v) l (𝓝 (referencePairing q v s)) := by
    refine tendsto_moving_pairing (p := q s) (ρ := q)
      (φ := fun z => Real.log (productDensity N (v z.1) z.2)) hs he
      (ht'.mono fun u hu => ⟨ae_of_all _ (h.nonneg u), h.mass u hu⟩)
      hv.log_product_continuous (fun _ => hv.log_product_bounded) ?_
    refine (hlim _ hb.measurable hb.bounded).congr' ?_
    filter_upwards [h.agree.filter_mono (hle.trans inf_le_right)] with u hu
    exact integral_congr_ae (hu.symm.mul (ae_eq_refl _))
  have hy : Tendsto (curve q A v) l (𝓝 (curve q A v s)) :=
    (((ha s hs).tendsto.mono_left he).sub hx).div_const _
  exact (tendsto_nhds_unique_of_eventuallyEq (hy.sub_const (curve q A v 0))
    ((hc s hs).tendsto.mono_left he) (hh.filter_mono (hle.trans inf_le_right))).trans
    (hr.integral s hs)

theorem pairing_balance (hN : 0 < N) (ha : IntegralBalance A D t)
    (hr : IntegralBalance (curve q A v) I t) :
    IntegralBalance (referencePairing q v) (fun s => D s - N * I s) t := by
  refine ⟨ha.integrable.sub (hr.integrable.const_mul _), fun s hs => ?_⟩
  have hi := uIcc_subset_uIcc (left_mem_uIcc (a := (0 : ℝ)) (b := t)) (Icc_subset_uIcc hs)
  rw [intervalIntegral.integral_sub (ha.integrable.mono_set hi)
      ((hr.integrable.mono_set hi).const_mul _), intervalIntegral.integral_const_mul,
    ← hr.increment s hs, ← ha.increment s hs, mul_sub]
  simp only [curve, mul_div_cancel₀ _ (Nat.cast_pos.mpr hN : (0 : ℝ) < N).ne']
  ring

end RoughReference

end JabinWang
