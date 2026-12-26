import JabinWang.PeriodicLpGrowth
import JabinWang.ReferenceMoments

/-!
# Reference moments from Hessian growth

The sum of the absolute Hessian entries controls each second derivative
and the trace. A bounded remainder in the reference equation then gives
the same type of control on the time derivative, with a smaller tilt.
-/

namespace JabinWang
open MeasureTheory Finset

variable {d : ℕ} {A B C σ : ℝ}

/-- An affine upper bound transfers a local exponential moment. The
coefficient may vanish, including when the diffusion coefficient is zero. -/
theorem HasLocalExpMoment.of_affine_bound {f g : ℝ × Cell d → ℝ}
    (hf : HasLocalExpMoment f) (hg : Measurable g)
    (hle : ∀ᵐ z ∂cellTimeVolume d, |g z| ≤ C * |f z| + B) : HasLocalExpMoment g := by
  obtain ⟨_, a, ha, hi⟩ := hf
  let b := a / (|C| + 1)
  have hb : 0 < b := by unfold b; positivity
  have hc : b * C ≤ a := by
    refine (mul_le_mul_of_nonneg_left ((le_abs_self C).trans (le_add_of_nonneg_right
      zero_le_one)) hb.le).trans_eq ?_
    exact div_mul_cancel₀ _ (by positivity : |C| + 1 ≠ 0)
  refine ⟨hg, b, hb, (hi.smul (Real.exp (b * B))).mono
    (measurable_const.mul (continuous_abs.measurable.comp hg)).exp.aestronglyMeasurable ?_⟩
  filter_upwards [hle] with z hz
  rw [Pi.smul_apply, smul_eq_mul, mul_comm (Real.exp (b * B)), ← Real.exp_add,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.exp_le_exp]
  refine (mul_le_mul_of_nonneg_left hz hb.le).trans ?_
  rw [mul_add, ← mul_assoc]
  exact add_le_add_right (mul_le_mul_of_nonneg_right hc (abs_nonneg _)) _

variable {E : Type*}
  {r : ℝ → Cell d → ℝ} {P : ℝ → InteractionFields (Cell d) d}
  {R : ReferenceEquation (Cell d) E}

/-- Triangle inequality over the diagonal, which injects into the full
index set even in dimension zero. -/
theorem abs_trace_le_hessian_sum (H : Fin (d * d) → ℝ) :
    |∑ j : Fin d, H (finProdFinEquiv (j, j))| ≤ ∑ k, |H k| := by
  let diag : Fin d ↪ Fin (d * d) :=
    ⟨fun j => finProdFinEquiv (j, j), fun _ _ h => congrArg Prod.fst (finProdFinEquiv.injective h)⟩
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [sum_map, diag, Function.Embedding.coeFn_mk] using
    sum_le_univ_sum_of_nonneg (s := univ.map diag) (fun k => abs_nonneg (H k))

/-- A bound on the lower order terms in the reference equation controls
the time derivative by the same envelope as the Hessian. -/
theorem time_bound_of_trace
    (htrace : ∀ᵐ z ∂cellTimeVolume d, R.lap z.1 z.2 =
      ∑ j : Fin d, (P z.1).hess (finProdFinEquiv (j, j)) z.2)
    (hrem : ∀ᵐ z ∂cellTimeVolume d, |R.dt z.1 z.2 - σ * R.lap z.1 z.2| ≤ B) :
    ∀ᵐ z ∂cellTimeVolume d,
      |R.dt z.1 z.2| ≤ |σ| * (∑ k, |(P z.1).hess k z.2|) + B := by
  filter_upwards [htrace, hrem] with z ht hb
  have h := abs_add_le (R.dt z.1 z.2 - σ * R.lap z.1 z.2) (σ * R.lap z.1 z.2)
  rw [sub_add_cancel, abs_mul, add_comm] at h
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) hb)
  rw [ht]
  exact abs_trace_le_hessian_sum (d := d) (fun k => (P z.1).hess k z.2)

/-- Derivative moments follow from the growth estimates before the
space-time weak partials have been identified. -/
theorem derivativeMoments_of_growth
    (hmt : Measurable (Function.uncurry R.dt))
    (hmh : ∀ k, Measurable (fun z : ℝ × Cell d => (P z.1).hess k z.2))
    (hph : ∀ k, SpacePeriodic (fun z : ℝ × Cell d => (P z.1).hess k z.2))
    (hA : 0 ≤ A)
    (hlp : ∀ᵐ s ∂volume, LpGrowth (torusVolume d) (fun x => ∑ k, |(P s).hess k x|) A)
    (hdt : ∀ᵐ z ∂cellTimeVolume d,
      |R.dt z.1 z.2| ≤ C * (∑ k, |(P z.1).hess k z.2|) + B) :
    HasLocalExpMoment (Function.uncurry R.dt) ∧
      ∀ k, HasLocalExpMoment (fun z : ℝ × Cell d => (P z.1).hess k z.2) := by
  let H := fun z : ℝ × Cell d => ∑ k, |(P z.1).hess k z.2|
  have hnn (z) : 0 ≤ H z := sum_nonneg fun _ _ => abs_nonneg _
  have hm : Measurable H := Finset.measurable_sum _ fun k _ =>
    continuous_abs.measurable.comp (hmh k)
  have hp : SpacePeriodic H := by
    intro a z
    exact sum_congr rfl fun k _ => congrArg abs (hph k a z)
  have hH : HasLocalExpMoment H := by
    apply HasLocalExpMoment.of_periodic_lpGrowth hm hp hA
    simp only [abs_of_nonneg (hnn _)]
    exact hlp
  refine ⟨hH.of_affine_bound hmt (C := C) (B := B) ?_, ?_⟩
  · simpa only [abs_of_nonneg (hnn _)] using hdt
  · intro k
    apply HasLocalExpMoment.of_periodic_lpGrowth_of_le (hmh k) (hph k) hA hlp
    exact ae_of_all _ fun s => ae_of_all _ fun x =>
      single_le_sum (f := fun i => |(P s).hess i x|) (fun _ _ => abs_nonneg _) (mem_univ k)

/-- The spatial growth hypothesis is the one in `InteractionFields.Bounds`.
The time derivative only needs an almost-everywhere bound on the cover. -/
theorem TorusReferenceMoments.of_growth
    (hd : PeriodicDerivatives (Function.uncurry r) (Function.uncurry R.dt)
      (fun j z => (P z.1).grad j z.2) (fun k z => (P z.1).hess k z.2))
    (hpos : ∃ c : ℝ, 0 < c ∧ ∀ z : ℝ × Cell d, c ≤ r z.1 z.2)
    (hbound : ∃ c : ℝ, ∀ z : ℝ × Cell d, r z.1 z.2 ≤ c)
    (hgrad : ∃ b : ℝ, ∀ j (z : ℝ × Cell d), ‖(P z.1).grad j z.2‖ ≤ b)
    (hmg : ∀ j, Measurable (fun z : ℝ × Cell d => (P z.1).grad j z.2))
    (hmt : Measurable (Function.uncurry R.dt))
    (hmh : ∀ k, Measurable (fun z : ℝ × Cell d => (P z.1).hess k z.2))
    (hph : ∀ k, SpacePeriodic (fun z : ℝ × Cell d => (P z.1).hess k z.2))
    (hA : 0 ≤ A)
    (hlp : ∀ᵐ s ∂volume, LpGrowth (torusVolume d) (fun x => ∑ k, |(P s).hess k x|) A)
    (hdt : ∀ᵐ z ∂cellTimeVolume d,
      |R.dt z.1 z.2| ≤ C * (∑ k, |(P z.1).hess k z.2|) + B) :
    TorusReferenceMoments r P R := by
  obtain ⟨ht, hH⟩ := derivativeMoments_of_growth (P := P) (R := R) hmt hmh hph hA hlp hdt
  exact ⟨hd, hpos, hbound, hgrad, hmg, ht, hH⟩

end JabinWang
