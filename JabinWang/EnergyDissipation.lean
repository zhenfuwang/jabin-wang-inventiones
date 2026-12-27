import JabinWang.EnergyBalance
import JabinWang.RelativeGronwall

/-!
# Cumulative gradient control and an integral comparison with dissipation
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

/-- The cumulative dissipative term can be retained under the same
exponential and constant-forcing coefficients. -/
theorem with_dissipation {H g J : ℝ → ℝ} {A D a₀ : ℝ}
    (hh : IntegralBalance H g T) (hJ : IntervalIntegrable J volume 0 T)
    (hj : ∀ t, 0 ≤ J t) (ha₀ : 0 ≤ a₀) (hA : 0 ≤ A)
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), g t + a₀ * J t ≤ A * H t + D) (ht : t ∈ Icc 0 T) :
    H t + a₀ * (∫ s in (0:ℝ)..t, J s) ≤
      exp (A*t) * H 0 + RelativeFlow.response A t * D := by
  let u := fun s => H s + a₀ * (∫ x in (0:ℝ)..s, J x)
  have hu : IntegralBalance u (fun s => g s + a₀ * J s) T := by
    refine ⟨hh.integrable.add (hJ.const_mul _),fun s hs => ?_⟩
    have hsub := Set.uIcc_subset_uIcc (Set.left_mem_uIcc (a := (0:ℝ)) (b := T))
      (Set.Icc_subset_uIcc hs)
    have hg := hh.integrable.mono_set hsub
    have hi := hJ.mono_set hsub
    rw [intervalIntegral.integral_add hg (hi.const_mul _),intervalIntegral.integral_const_mul,
      ← hh.increment s hs]
    simp only [u,intervalIntegral.integral_same,mul_zero,add_zero]
    ring
  have hb : ∀ᵐ s ∂volume.restrict (Icc 0 T), g s + a₀ * J s ≤ A * u s + D := by
    filter_upwards [hr,ae_restrict_mem measurableSet_Icc] with s hs hm
    refine hs.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ hA) le_rfl)
    exact le_add_of_nonneg_right (mul_nonneg ha₀ (intervalIntegral.integral_nonneg hm.1
      (fun x _ => hj x)))
  simpa only [u,intervalIntegral.integral_same,mul_zero,add_zero] using
    RelativeFlow.gronwall hu hA hb ht

noncomputable def gradientGap (P Q : Fin d → Cell d → ℝ) :=
  ∑ j, squareGap (torusVolume d) (P j) (Q j)

noncomputable def integratedGap (P Q : ℝ → Fin d → Cell d → ℝ) (t : ℝ) :=
  ∫ s in (0:ℝ)..t, gradientGap (P s) (Q s)

theorem gap_nonneg (P Q : Fin d → Cell d → ℝ) : 0 ≤ gradientGap P Q :=
  sum_nonneg fun _ _ => squareGap_nonneg _ _ _

theorem integrated_nonneg (P Q : ℝ → Fin d → Cell d → ℝ) (ht : 0 ≤ t) :
    0 ≤ integratedGap P Q t :=
  intervalIntegral.integral_nonneg ht fun _ _ => gap_nonneg _ _

theorem gap_integrable (hp : RegularDensity p P c B C) (hq : RegularDensity q Q b B' C')
    (hT : 0 ≤ T) : IntervalIntegrable (fun t => gradientGap (P t) (Q t)) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
  refine integrable_finset_sum univ fun j _ => ?_
  have hi : Integrable (fun z : ℝ × Cell d => (P z.1 j z.2 - Q z.1 j z.2)^2) (cellSlab d T) := by
    refine Integrable.of_bound (((hp.measurable j).sub (hq.measurable j)).pow_const 2).aestronglyMeasurable
      ((C+C')^2) (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.mpr (((abs_sub _ _).trans
      (add_le_add (hp.grad_bound j z) (hq.grad_bound j z))).trans (le_abs_self _))
  exact hi.integral_prod_left

end FlowEnergy

end JabinWang
