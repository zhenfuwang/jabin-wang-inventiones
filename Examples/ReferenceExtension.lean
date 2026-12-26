import JabinWang

/-!
# Extending a density specified on a closed time interval

The supplied density is zero outside the interval. The extension
used in the logarithmic test must be positive on the entire cover.
-/

namespace JabinWang.Examples
open MeasureTheory Set

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem weak_one (v : Cell d) :
    WeakPartial volume (fun _ => 1) (fun _ => 0) v := by
  intro ψ hψ hs
  have hdψ : Continuous (fun x => fderiv ℝ ψ x v) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun _ => (1 : ℝ)) (g := ψ) (v := v) (μ := volume)
    (by simp)
    (by simpa using hdψ.integrable_of_hasCompactSupport (μ := volume) (hs.fderiv_apply ℝ v))
    (by simpa using hψ.continuous.integrable_of_hasCompactSupport (μ := volume) hs)
    (differentiable_const _) (hψ.differentiable (by simp))
  simpa using h

example {T : ℝ} (ht : 0 < T) {e : Fin d → E} (he : Orthonormal ℝ e) :
    let r := fun s (_ : Cell d) => if s ∈ Icc (0 : ℝ) T then (1 : ℝ) else 0
    ∃ r' P', ∃ R' : ReferenceEquation (Cell d) E,
      EqOn r' r (Icc 0 T) ∧ TorusLogMoments r' P' e R' ∧
      ∀ s x, 0 < r' s x := by
  intro r
  let P : ℝ → InteractionFields (Cell d) d := fun _ => ⟨0, 0, 0, 0⟩
  let R : ReferenceEquation (Cell d) E := ⟨0, 0, 0, 0, 0⟩
  have hr {s} (hs : s ∈ Icc 0 T) : r s = fun _ => 1 := funext fun _ => if_pos hs
  have h : ReferenceSlab r P R T := by
    constructor
    · exact (continuousOn_const (c := (1 : ℝ))).congr fun z hz => congrFun (hr hz.1) z.2
    · exact Measurable.ite (measurableSet_Icc.preimage measurable_fst)
        measurable_const measurable_const
    · exact fun _ _ _ _ => rfl
    · exact fun _ => measurable_const
    · exact fun _ => measurable_const
    · exact fun _ _ _ _ _ => rfl
    · exact measurable_const
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [hr hs]
      exact ⟨fun j => weak_one _, by simp [P, WeakPartial]⟩
  have hw : ReferenceTimeEquation r R.dt T := by
    intro ψ _ _ η _ _
    simp only [R, Pi.zero_apply, zero_mul, integral_zero, intervalIntegral.integral_zero, neg_zero]
    apply intervalIntegral.integral_zero_ae
    rw [uIoc_of_le ht.le]
    filter_upwards with s
    intro hs
    rw [hr (Ioc_subset_Icc_self hs), hr (left_mem_Icc.mpr ht.le), sub_self, zero_mul]
  obtain ⟨r', P', R', hreg, heq, _, _⟩ := h.extend ht (c := 1) zero_lt_one
    (fun s hs x => by rw [hr hs]) (G := 0) (by simp [P]) (A := 0) le_rfl
    (fun s _ n _ => by simp [P]) (B := 0) (L := 0) (by simp [TimeGrowth, R]) hw
  obtain ⟨c, hc, hlo⟩ := hreg.positive
  exact ⟨r', P', R', heq, hreg.log he, fun s x => hc.trans_le (hlo (s, x))⟩

end JabinWang.Examples
