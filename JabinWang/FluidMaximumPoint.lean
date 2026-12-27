import JabinWang.FluidPressure

/-!
# One-sided time and second spatial derivative tests at a maximum
-/

namespace JabinWang
namespace Fluid

open MeasureTheory Set Filter SquareGreen
open scoped ContDiff Topology

noncomputable section

variable {f g : Scalar} {u : Velocity} {σ t : ℝ} {z : Point}


/-- The time maximum may be at the final endpoint. Only the left
difference quotients are needed. -/
theorem maximum_time {g : ℝ → ℝ} {a t : ℝ}
    (h : ∀ s ∈ Icc 0 t, g s ≤ g t) (ht : 0 < t) (hd : HasDerivAt g a t) :
    0 ≤ a := by
  apply ge_of_tendsto hd.tendsto_slope_zero_left
  filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr ht)] with s hs
  rw [smul_eq_mul]
  exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hs.2.le)
    (sub_nonpos.mpr (h (t+s) ⟨by linarith [hs.1],by linarith [hs.2]⟩))

/-- The mean value theorem along the positive half-line suffices to
identify the sign of the second derivative. -/
theorem maximum_line {g g' : ℝ → ℝ} {b : ℝ}
    (h : ∀ s, g s ≤ g 0) (hd : ∀ s, HasDerivAt g (g' s) s)
    (h₂ : HasDerivAt g' b 0) : g' 0 = 0 ∧ b ≤ 0 := by
  have hm : IsLocalMax g 0 := Eventually.of_forall h
  have hz := hm.hasDerivAt_eq_zero (hd 0)
  refine ⟨hz,?_⟩
  by_contra! hb
  have he : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < g' s := by
    filter_upwards [h₂.tendsto_slope_zero_right.eventually (lt_mem_nhds hb),
      eventually_mem_nhdsWithin] with s hs hpos
    change 0 < s at hpos
    simp only [zero_add,hz,sub_zero,smul_eq_mul] at hs
    exact pos_of_mul_pos_right hs (inv_pos.mpr hpos).le
  obtain ⟨a,ha,hp⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  change 0 < a at ha
  obtain ⟨s,hs,hs'⟩ := exists_hasDerivAt_eq_slope g g' ha
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
  have hlt : 0 < g' s := hp hs
  rw [hs',sub_zero] at hlt
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h a)) ha.le)) hlt

theorem Smooth.line (hf : Smooth f) (z v : Point) (s : ℝ) :
    HasDerivAt (fun a : ℝ => f (z + a • v)) (D v f (z + s • v)) s := by
  have h := ((hasDerivAt_id' s).smul_const v).const_add z
  rw [one_smul] at h
  exact (hf.differentiable _).hasFDerivAt.comp_hasDerivAt s h

theorem Smooth.space_maximum (hf : Smooth f) {x : Cell 2}
    (hm : ∀ y, f (t,y) ≤ f (t,x)) (j : Fin 2) :
    D (spaceAxis j) f (t,x) = 0 ∧ D (spaceAxis j) (D (spaceAxis j) f) (t,x) ≤ 0 := by
  have hg (s : ℝ) : f ((t,x) + s • spaceAxis j) ≤ f ((t,x) + (0 : ℝ) • spaceAxis j) := by
    have he : (t,x) + s • spaceAxis j = (t,x + s • (Pi.single j 1 : Cell 2)) := by
      exact Prod.ext (by simp [spaceAxis]) rfl
    rw [zero_smul,add_zero,he]
    exact hm _
  have hh := maximum_line hg (hf.line (t,x) (spaceAxis j))
    ((hf.derivative (spaceAxis j)).line (t,x) (spaceAxis j) 0)
  simpa only [zero_smul,add_zero] using hh

theorem Smooth.dt_nonpos (hf : Smooth f) {x : Cell 2} (hσ : 0 ≤ σ)
    (he : imbalance u σ f (t,x) = 0) (hm : ∀ y, f (t,y) ≤ f (t,x)) :
    dt f (t,x) ≤ 0 := by
  obtain ⟨hx,hxx⟩ := hf.space_maximum hm 0
  obtain ⟨hy,hyy⟩ := hf.space_maximum hm 1
  simp only [imbalance,transport,laplace,dx,dy,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
    Pi.mul_apply,smul_eq_mul,hx,hy,mul_zero,add_zero] at he
  exact (sub_eq_zero.mp he).trans_le (mul_nonpos_of_nonneg_of_nonpos hσ (add_nonpos hxx hyy))

end

end Fluid

end JabinWang
