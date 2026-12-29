import JabinWang.JFA.Approximation
import JabinWang.JFA.TimeCorrection

/-!
# An affine inward shift in time

The mollifier has support of radius twice its inner radius. Shifting
both endpoints by three times this radius leaves a full radius of
clearance for distributional testing.
-/

namespace JabinWang.JFA
open MeasureTheory Metric Set Filter
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {T : ℝ} {u : Point V}

def radius (T : ℝ) (j : ℕ) : ℝ := T / 12 * level j

theorem radius_pos (hT : 0 < T) (j : ℕ) : 0 < radius T j :=
  mul_pos (by positivity) (level_pos j)

theorem radius_le (hT : 0 < T) (j : ℕ) : radius T j ≤ T / 12 :=
  mul_le_of_le_one_right (by positivity) (level_le_one j)

theorem radius_limit (T : ℝ) : Tendsto (radius T) atTop (𝓝 0) := by
  simpa [radius] using level_limit.const_mul (T/12)

def inward (T : ℝ) (j : ℕ) (u : Point V) : Point V :=
  (3 * radius T j + (1 - level j / 2) * u.1, u.2)

theorem inward_smooth (T : ℝ) (j : ℕ) : ContDiff ℝ ∞ (inward (V := V) T j) :=
  (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd

omit [InnerProductSpace ℝ V] in
theorem inward_dist (hu : u.1 ∈ Icc 0 T) (j : ℕ) :
    dist (inward T j u) u ≤ 3 * radius T j := by
  rw [Prod.dist_eq,Real.dist_eq,show (inward T j u).2 = u.2 from rfl,
    dist_self, max_eq_left (abs_nonneg _),abs_le]
  have h := level_pos j
  simp only [inward,radius]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hu.2 h.le, mul_nonneg hu.1 h.le]

omit [InnerProductSpace ℝ V] in
theorem inward_ball (hT : 0 < T) (hu : u.1 ∈ Icc 0 T) (j : ℕ) :
    closedBall (inward T j u) (2 * radius T j) ⊆ Ioo 0 T ×ˢ (univ : Set (Phase V)) := by
  intro y hy
  have hy' : |y.1 - (inward T j u).1| ≤ 2 * radius T j := by
    rw [← Real.dist_eq]
    rw [mem_closedBall,Prod.dist_eq] at hy
    exact (le_max_left _ _).trans hy
  have h0 : 0 ≤ 1 - level j / 2 := by linarith [level_le_one j]
  have hp := radius_pos hT j
  have hb : 3 * radius T j + (1 - level j / 2) * T = T - 3 * radius T j := by
    unfold radius
    ring
  have ha := abs_le.mp hy'
  simp only [inward] at ha
  exact ⟨⟨by linarith [mul_nonneg h0 hu.1],
    by linarith [mul_le_mul_of_nonneg_left hu.2 h0]⟩, mem_univ _⟩

omit [InnerProductSpace ℝ V] in
theorem inward_closed (hT : 0 < T) (hu : u.1 ∈ Icc 0 T) (j : ℕ) :
    closedBall (inward T j u) (2 * radius T j) ⊆ Icc 0 T ×ˢ (univ : Set (Phase V)) :=
  (inward_ball hT hu j).trans (prod_mono Ioo_subset_Icc_self (Subset.refl _))

theorem fderiv_inward (T : ℝ) (j : ℕ) (u v : Point V) :
    fderiv ℝ (inward T j) u v = ((1 - level j / 2) * v.1, v.2) := by
  have h := ((((hasFDerivAt_fst (𝕜 := ℝ) (p := u)).const_mul
    (1 - level j / 2)).const_add (3 * radius T j)).prodMk hasFDerivAt_snd)
  unfold inward
  rw [h.fderiv]
  rfl

theorem inward_derivative {φ : Point V → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (T : ℝ) (j : ℕ) (u v : Point V) :
    fderiv ℝ (φ ∘ inward T j) u v =
      fderiv ℝ φ (inward T j u) ((1 - level j / 2) * v.1, v.2) := by
  rw [fderiv_comp _ (hφ.differentiable (by simp) _) ((inward_smooth _ _).differentiable
    (by simp) _), ContinuousLinearMap.comp_apply, fderiv_inward]

theorem inward_streaming {φ : Point V → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hT : 0 < T) (j : ℕ) (u : Point V) :
    streaming (φ ∘ inward T j) u =
      fderiv ℝ φ (inward T j u) (1,0,0) + fderiv ℝ φ (inward T j u) (0,u.2.2,0) -
      6 / T * (radius T j * fderiv ℝ φ (inward T j u) (1,0,0)) := by
  have hv : ((1 - level j / 2) * 1, u.2.2, (0 : V)) =
      ((1,0,0) : Point V) + (0,u.2.2,0) - (level j / 2) • ((1,0,0) : Point V) := by
    ext <;> simp
  rw [streaming,inward_derivative hφ]
  simp only [hv, map_sub, map_add,map_smul,smul_eq_mul]
  unfold radius
  field_simp
  ring

theorem inward_divV {d : ℕ} {G : Point V → V} (hG : ContDiff ℝ ∞ G)
    (e : OrthonormalBasis (Fin d) ℝ V) (T : ℝ) (j : ℕ) (u : Point V) :
    divV e (G ∘ inward T j) u = divV e G (inward T j u) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have hh : ContDiff ℝ ∞ (fun v => ⟪e i,G v⟫) := contDiff_const.inner ℝ hG
  simpa only [Function.comp_def,mul_zero] using
    inward_derivative hh T j u (0,0,e i)

end
end JabinWang.JFA
