import JabinWang.InviscidLogGradient

/-!
# Recovering the lower bound from a bounded logarithm

The real logarithm in Lean is defined even at zero. A bound on the
logarithm therefore leaves open a zero set. Continuity, connectedness
and unit mass remove that possibility. All estimates below apply to
the a.e. representative of the density.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set Real

variable {d : ℕ} {u : Cell d → ℝ} {J t B C : ℝ} {r : ℝ → Cell d → ℝ}
  {p : ℝ × Cell d → ℝ}

theorem lower_of_log_bound (hu : Continuous u) (h0 : ∀ x, 0 ≤ u x)
    (hm : (∫ x, u x ∂torusVolume d) = 1)
    (hb : ∀ᵐ x ∂volume, -J ≤ log (u x)) :
    ∀ x, exp (-J) ≤ u x := by
  have ha : ∀ᵐ x ∂volume, u x = 0 ∨ exp (-J) ≤ u x := by
    filter_upwards [hb] with x hx
    rcases (h0 x).eq_or_lt with he | hp
    · exact Or.inl he.symm
    exact Or.inr ((exp_le_exp.mpr hx).trans_eq (exp_log hp))
  have hs : IsClosed {x | u x = 0 ∨ exp (-J) ≤ u x} :=
    (isClosed_eq hu continuous_const).union (isClosed_le continuous_const hu)
  have gap (x) : u x = 0 ∨ exp (-J) ≤ u x :=
    closure_minimal (Set.Subset.rfl) hs (Measure.dense_of_ae ha x)
  have hn : ∃ y, u y ≠ 0 := by
    by_contra! hz
    simp [hz] at hm
  obtain ⟨y, hy⟩ := hn
  have h := (gap y).resolve_left hy
  intro x
  rcases gap x with hx | hx
  · have hp := exp_pos (-J)
    obtain ⟨z,hz⟩ := intermediate_value_univ x y hu (show exp (-J) / 2 ∈ Icc (u x) (u y) from
      ⟨hx.le.trans (half_pos hp).le, (half_lt_self hp).le.trans h⟩)
    rcases gap z with he | he
    · exact False.elim ((half_pos hp).ne' (hz.symm.trans he))
    exact False.elim ((half_lt_self hp).not_ge (he.trans_eq hz))
  exact hx

theorem W1Reference.log_bound (h : W1Reference r t 0 B C)
    (hp : SelectedDensity r p t 0 B (d * C)) (hJ : 0 ≤ J)
    (hs : ∀ᵐ q ∂volume.restrict (Icc 0 t), W1Slice (fun x => log (r q x)) J J) :
    W1Reference r t (exp (-J)) B (B * J) := by
  have hv := hp.regular (mul_nonneg (Nat.cast_nonneg _) h.gradient_nonneg)
  have hl : ∀ᵐ q ∂volume.restrict (Icc 0 t), ∀ x, exp (-J) ≤ p (q,x) := by
    filter_upwards [hp.agree, hs] with q he hq
    refine lower_of_log_bound (hv.slices q).continuous (hv.slices q).lower (hp.mass q) ?_
    filter_upwards [he, hq.cover] with x hx hu
    exact (abs_le.mp hu).1.trans_eq (congrArg log hx.symm)
  refine ⟨h.measurable, h.periodic, h.initial, ?_, ?_, h.density_nonneg,
    mul_nonneg h.density_nonneg hJ⟩
  · filter_upwards [hp.agree,hl] with q he hq
    exact ae_restrict_of_ae (he.mono fun x hx => (hq x).trans_eq hx)
  filter_upwards [hp.agree,hl,h.spatial,hs] with q he hq hw hj
  have hr : RegularSlice (fun x => p (q,x)) (spatialGradient p q) (exp (-J)) (d * C) :=
    ⟨(hv.slices q).toTorusW11, (hv.slices q).continuous, hq,
      (hv.slices q).measurable, (hv.slices q).bound⟩
  obtain ⟨g,hg,hb⟩ := hj.gradient
  have hh := hr.score_product (exp_pos _) (fun x => (Real.le_norm_self _).trans
    (hp.bounded (q,x))) he hw.periodic hg
  refine ⟨hw.bounded, _, hh, fun j => ?_⟩
  filter_upwards [hw.bounded,hb j] with x hu hx
  exact (abs_mul _ _).le.trans (mul_le_mul hu hx (abs_nonneg _) h.density_nonneg)

end JabinWang.Inviscid
