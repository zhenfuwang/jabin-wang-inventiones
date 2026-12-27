import JabinWang.IntegrableFlux
import JabinWang.InteriorTime
import JabinWang.WeakTimeBalance
import JabinWang.TestGradient

/-!
# Time traces from the compact reference equation

A product of a fixed torus test and a scalar cutoff gives the
one-dimensional balance. Continuity of the spatial pairing then
recovers every endpoint identity, including the terminal trace.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set Finset
open scoped ContDiff

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {K : Fin d → Cell d → ℝ}
  {r : ℝ → Cell d → ℝ} {ψ : Cell d → ℝ} {σ t : ℝ}

theorem flux_mul (hψ : PeriodicTest ψ) (u : Cell d → ℝ) (v : Fin d → Cell d → ℝ)
    (σ a : ℝ) :
    cellFluxAction u v σ (fun x => ψ x * a) = cellFluxAction u v σ ψ * a := by
  have he : (fun x => ψ x * a) = a • ψ := funext fun x => mul_comm _ _
  unfold cellFluxAction
  rw [he, Finset.sum_mul]
  apply sum_congr rfl
  intro j _
  rw [hψ.partial_smul, (hψ.partial j).partial_smul]
  simp only [Pi.smul_apply, smul_eq_mul, mul_comm a, ← mul_assoc, integral_mul_const, add_mul]

noncomputable def cellObservation (r : ℝ → Cell d → ℝ) (ψ : Cell d → ℝ) (s : ℝ) :=
  ∫ x, r s x * ψ x ∂torusVolume d

noncomputable def fluxObservation (K : Fin d → Cell d → ℝ) (F : Cell d → E)
    (r : ℝ → Cell d → ℝ) (e : Fin d → E) (σ : ℝ) (ψ : Cell d → ℝ) (s : ℝ) :=
  cellFluxAction (r s) (functionVelocity K F r e s) σ ψ

theorem function_flux_balance (h : FunctionFluxEquation K F r e σ t)
    (hψ : PeriodicTest ψ) (hi : IntervalIntegrable (cellObservation r ψ) volume 0 t) :
    InteriorBalance (cellObservation r ψ) (fluxObservation K F r e σ ψ) t := by
  intro η hη
  have he := h (fun z => ψ z.2 * η z.1)
    ((hψ.1.comp contDiff_snd).mul (hη.smooth.comp contDiff_fst))
    (fun b z => by simp only [Prod.snd_add, Prod.fst_add, add_zero, hψ.2 b z.2])
    (hη.product (fun z => ψ z.2))
  have hc := hη.smooth.continuous_deriv (by simp)
  have hd := hc.intervalIntegrable (μ := volume) 0 t
  simp only [deriv_const_mul_field, ← mul_assoc, integral_mul_const, flux_mul hψ] at he
  simp only [sub_mul]
  rw [intervalIntegral.integral_sub (hi.mul_continuousOn hc.continuousOn) (hd.const_mul _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hη.smooth.differentiable (by simp) x)
      hd, hη.terminal, zero_sub, mul_neg, sub_neg_eq_add]
  exact he

theorem interior_time_balance {p w : ℝ → ℝ} (h : InteriorBalance p w t) (ht : 0 ≤ t)
    (hp : IntervalIntegrable p volume 0 t) (hw : IntervalIntegrable w volume 0 t) :
    WeakTimeBalance p (fun u => ∫ q in (0 : ℝ)..u, w q) t :=
  ⟨hp, w, hw, ae_of_all _ fun _ => rfl, fun _ => h.extend ht le_rfl hp hw⟩

theorem interior_interval {p w : ℝ → ℝ} (h : InteriorBalance p w t) (ht : 0 < t)
    (hp : Continuous p) (hw : IntervalIntegrable w volume 0 t)
    {q u : ℝ} (hq : 0 ≤ q) (hqu : q ≤ u) (hu : u ≤ t) :
    p u - p q = ∫ v in q..u, w v := by
  have he := (interior_time_balance h ht.le (hp.intervalIntegrable _ _) hw).endpoints ht.le
  have hc := intervalIntegral.continuousOn_primitive_interval' hw left_mem_uIcc
  rw [uIcc_of_le ht.le] at hc
  have ha := Measure.eqOn_Icc_of_ae_eq volume ht.ne he
    (hp.continuousOn.sub continuousOn_const) hc
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (hw.mono_set (uIcc_subset_uIcc (left_mem_uIcc) (mem_uIcc_of_le hq (hqu.trans hu))))
    (hw.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le hq (hqu.trans hu))
      (mem_uIcc_of_le (hq.trans hqu) hu)))
  have hl := ha (show q ∈ Icc 0 t from ⟨hq,hqu.trans hu⟩)
  have hr := ha (show u ∈ Icc 0 t from ⟨hq.trans hqu,hu⟩)
  dsimp only at hl hr
  linarith only [hi, hl, hr]

end JabinWang.Inviscid
