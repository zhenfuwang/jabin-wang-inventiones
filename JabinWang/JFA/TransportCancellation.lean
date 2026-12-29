import JabinWang.JFA.TestDivergence

/-!
# The transport divergence on a fixed phase slice

The free coefficient depends only on velocity and the force only on
position. Summing the directional identities in an orthonormal basis
gives the nonconservative form for the strong solution.
-/

namespace JabinWang.JFA
open MeasureTheory Set ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {d : ℕ} (e : OrthonormalBasis (Fin d) ℝ V)

theorem expand_direction (D : V →L[ℝ] Phase V) (L : Phase V →L[ℝ] ℝ) (b : V) :
    ∑ j, ⟪e j,b⟫ * L (D (e j)) = L (D b) := by
  have h := congrArg (L.comp D) (e.sum_repr' b)
  simpa only [map_sum,map_smul,smul_eq_mul,comp_apply] using h

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {m : Measure (Phase V)} {q φ : Phase V → ℝ} {A G : Phase V → V}
  {dx dv : Measure V} [dx.IsAddHaarMeasure] {b : V → V} {M : ℝ}

omit [BorelSpace V] [FiniteDimensional ℝ V] in
theorem combine_directions (D : V →L[ℝ] Phase V) (u : Phase V → V)
    (h : ∀ j, Vanishes m (fun z => ⟪e j,u z⟫ *
      testDiv q (fun y => ⟪A y,e j⟫) φ (D (e j)) z)) :
    Vanishes m (fun z => q z * fderiv ℝ φ z (D (u z)) + ⟪A z,u z⟫ * φ z) := by
  have hh := Vanishes.sum h
  have he (z : Phase V) :
      (∑ j, ⟪e j,u z⟫ * testDiv q (fun y => ⟪A y,e j⟫) φ (D (e j)) z) =
        q z * fderiv ℝ φ z (D (u z)) + ⟪A z,u z⟫ * φ z := by
    rw [← expand_direction e D,← e.sum_inner_mul_inner (A z) (u z),
      Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by unfold testDiv; ring)
  simpa only [he] using hh

include e

theorem streaming_div (hq : LocallyIntegrable q m) (ha : LocallyIntegrable A m)
    (hx : ∀ v, WeakPartial m q (fun z => ⟪A z,v⟫) (v,0))
    (hd : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    Vanishes m (fun z => q z * fderiv ℝ φ z (z.2,0) + ⟪A z,z.2⟫ * φ z) := by
  refine combine_directions e (A := A) (q := q) (φ := φ) (inl ℝ V V) Prod.snd (fun j => ?_)
  refine tangent_div hq (by simpa only [real_inner_comm (e j)] using inner_local ha (e j))
    (hx (e j)) hd hs (contDiff_const.inner ℝ contDiff_snd) (fun z => ?_)
  rw [fderiv_inner_apply ℝ (differentiableAt_const (e j)) differentiableAt_snd]
  simp [fderiv_snd]

theorem acceleration_div (hq : LocallyIntegrable q (dx.prod dv)) (hg : LocallyIntegrable G (dx.prod dv))
    (hv : ∀ v, WeakPartial (dx.prod dv) q (fun z => ⟪G z,v⟫) (0,v))
    (hd : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (hm : Measurable b) (hb : ∀ x, ‖b x‖ ≤ M) :
    Vanishes (dx.prod dv)
      (fun z => q z * fderiv ℝ φ z (0,b z.1) + ⟪G z,b z.1⟫ * φ z) := by
  refine combine_directions e (A := G) (q := q) (φ := φ) (inr ℝ V V) (b ∘ Prod.fst)
    (fun j => ?_)
  have hh : Measurable (fun x => ⟪e j,b x⟫) :=
    (show Continuous (fun y => ⟪e j,y⟫) by fun_prop).measurable.comp hm
  refine spatial_multiplier hq (by simpa only [real_inner_comm (e j)] using inner_local hg (e j))
    (hv (e j)) hd hs hh (B := M) (fun x => ?_)
  exact (abs_real_inner_le_norm _ _).trans (by rw [e.norm_eq_one,one_mul]; exact hb x)

theorem transport_div (hq : LocallyIntegrable q (dx.prod dv)) (ha : LocallyIntegrable A (dx.prod dv))
    (hg : LocallyIntegrable G (dx.prod dv))
    (hx : ∀ v, WeakPartial (dx.prod dv) q (fun z => ⟪A z,v⟫) (v,0))
    (hv : ∀ v, WeakPartial (dx.prod dv) q (fun z => ⟪G z,v⟫) (0,v))
    (hd : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (hm : Measurable b) (hb : ∀ x, ‖b x‖ ≤ M) :
    Vanishes (dx.prod dv) (fun z => q z * fderiv ℝ φ z (z.2,b z.1) +
      (⟪A z,z.2⟫ + ⟪G z,b z.1⟫) * φ z) := by
  have h := (streaming_div e hq ha hx hd hs).add (acceleration_div e hq hg hv hd hs hm hb)
  have he (z : Phase V) :
      q z * fderiv ℝ φ z (z.2,0) + ⟪A z,z.2⟫ * φ z +
      (q z * fderiv ℝ φ z (0,b z.1) + ⟪G z,b z.1⟫ * φ z) =
      q z * fderiv ℝ φ z (z.2,b z.1) + (⟪A z,z.2⟫ + ⟪G z,b z.1⟫) * φ z := by
    have hsum := (fderiv ℝ φ z).map_add (z.2,0) (0,b z.1)
    simp only [Prod.mk_add_mk,add_zero,zero_add] at hsum
    rw [hsum]
    ring
  simpa only [he] using h

end
end JabinWang.JFA
