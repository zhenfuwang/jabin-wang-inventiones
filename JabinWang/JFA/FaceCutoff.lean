import JabinWang.JFA.Boundary

/-!
# Approximating the interior of a fundamental region

The cutoff vanishes on a neighborhood of every face, equals one
eventually at each interior point and has compact support in the
unbounded coordinates as well.
-/

namespace JabinWang.JFA
open Set Filter MeasureTheory Metric
open scoped ContDiff Topology
noncomputable section

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- No two distinct identified points can lie in the interior, and
the volume is concentrated there. -/
def Boundary.Interior [MeasurableSpace Y] (B : Boundary Y) (m : Measure Y) :=
  ∃ O : Set Y, IsOpen O ∧ (∀ᵐ x ∂m, x ∈ O) ∧
    ∀ x y, B.rel x y → x ≠ y → x ∉ O ∧ y ∉ O

variable [FiniteDimensional ℝ Y]

theorem face_cutoff {O : Set Y} (ho : IsOpen O) :
    ∃ χ : ℕ → Y → ℝ, (∀ n, ContDiff ℝ ∞ (χ n)) ∧ (∀ n, HasCompactSupport (χ n)) ∧
      (∀ n y, χ n y ∈ Icc (0 : ℝ) 1) ∧
      (∀ n, ∀ y ∉ O, ∀ᶠ z in 𝓝 y, χ n z = 0) ∧
      ∀ y ∈ O, Tendsto (fun n => χ n y) atTop (𝓝 1) := by
  obtain ⟨f,hf,hd,hb⟩ := ho.exists_smooth_support_eq
  let g (n : ℕ) (y : Y) := (n:ℝ) * f y - 1
  have hg (n) : ContDiff ℝ ∞ (g n) := (contDiff_const.mul hd).sub contDiff_const
  let u (n) := Real.smoothTransition ∘ g n
  refine ⟨fun n => radial n * u n,fun n =>
    (radial_smooth n).mul (Real.smoothTransition.contDiff.comp (hg n)),
    fun n => (radial_compact n).mul_right,?_,?_,?_⟩
  · intro n y
    have h := radial_mem n y
    exact ⟨mul_nonneg h.1 (Real.smoothTransition.nonneg _),
      (mul_le_of_le_one_right h.1 (Real.smoothTransition.le_one _)).trans h.2⟩
  · intro n y hy
    have he : f y = 0 := by simpa [← hf,Function.mem_support] using hy
    have h0 : g n y < 0 := by simp [g,he]
    filter_upwards [((hg n).continuous.continuousAt (x := y)).eventually (gt_mem_nhds h0)]
      with z hz
    exact (congrArg (radial n z * ·) (Real.smoothTransition.zero_of_nonpos hz.le)).trans
      (mul_zero _)
  · intro y hy
    have he : f y ≠ 0 := by simpa [← hf,Function.mem_support] using hy
    have hp := lt_of_le_of_ne (hb (mem_range_self y)).1 he.symm
    refine (radial_limit y).congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 / f y))]
      with n hn
    have h1 : 1 ≤ g n y := by
      have ht : 2 ≤ (n:ℝ) * f y := (div_le_iff₀ hp).mp hn
      unfold g
      linarith
    simp [u,Real.smoothTransition.one_of_one_le h1]

omit [FiniteDimensional ℝ Y] in
theorem Boundary.glued_interior {B : Boundary Y} {O : Set Y}
    (hi : ∀ x y, B.rel x y → x ≠ y → x ∉ O ∧ y ∉ O) {φ : ℝ × Y → ℝ}
    (h : ∀ y ∉ O, ∀ t, ∀ᶠ w in 𝓝 (t,y), φ w = 0) : B.Glued φ := by
  intro x y hxy t
  by_cases he : x = y
  · rw [he,sub_self,show ((0:ℝ),(0:Y)) = (0:ℝ × Y) from rfl]
    simp
  obtain ⟨hx,hy⟩ := hi x y hxy he
  have ht : Tendsto (fun w : ℝ × Y => w + (0,y-x)) (𝓝 (t,x)) (𝓝 (t,y)) := by
    have hh : Continuous (fun w : ℝ × Y => w + (0,y-x)) := continuous_id.add continuous_const
    simpa using hh.tendsto (t,x)
  filter_upwards [h x hx t,ht.eventually (h y hy t)] with w hw hv
  exact hv.trans hw.symm

end
end JabinWang.JFA
