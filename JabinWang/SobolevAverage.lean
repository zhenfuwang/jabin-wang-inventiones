import JabinWang.SmoothedMoments

/-!
# A pointwise bound for averages of periodic Sobolev fields

At scale `2 ^ (- (d + 1) * n)`, a normalized bump maps the cell
`L^(d+1)` norm to a pointwise bound growing like `2 ^ (d * n)`.
The unit neighborhood of any point meets at most three translated cells
per coordinate. The proof uses a weighted power inequality and the
volume of the inner cube of the bump.
-/

namespace JabinWang
open MeasureTheory Set ContinuousLinearMap
open scoped Topology

private theorem power_tangent {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (d : ℕ) :
    (d + 1 : ℝ) * b ^ d * a ≤ a ^ (d + 1) + d * b ^ (d + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h : 0 ≤ (a - b) * (a ^ (d + 1) - b ^ (d + 1)) := by
      rcases le_total b a with h | h
      · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (pow_le_pow_left₀ hb h _))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
          (sub_nonpos.mpr (pow_le_pow_left₀ ha h _))
    push_cast
    linear_combination b * ih + h

/-- Weighted Jensen inequality for an integer power of the absolute value. -/
theorem abs_integral_pow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {w f : Ω → ℝ} (d : ℕ) (hw : ∀ x, 0 ≤ w x)
    (hi : Integrable w μ) (h1 : ∫ x, w x ∂μ = 1)
    (hf : Integrable (fun x => w x * f x) μ)
    (hx : Integrable (fun x => w x * |f x| ^ (d + 1)) μ) :
    |∫ x, w x * f x ∂μ| ^ (d + 1) ≤ ∫ x, w x * |f x| ^ (d + 1) ∂μ := by
  let b := ∫ x, ‖w x * f x‖ ∂μ
  have hb : 0 ≤ b := integral_nonneg fun _ => norm_nonneg _
  rw [← Real.norm_eq_abs]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) _).trans ?_
  let C := (d + 1 : ℝ) * b ^ d
  let D := (d : ℝ) * b ^ (d + 1)
  have h : (∫ x, C * ‖w x * f x‖ ∂μ) ≤
      ∫ x, w x * |f x| ^ (d + 1) + D * w x ∂μ := by
    refine integral_mono (hf.norm.const_mul C) (hx.add (hi.const_mul D)) fun x => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw x)]
    unfold C D
    linear_combination mul_le_mul_of_nonneg_left (power_tangent (abs_nonneg (f x)) hb d) (hw x)
  rw [integral_const_mul, integral_add hx (hi.const_mul D), integral_const_mul, h1] at h
  change C * b ≤ _ at h
  change b ^ (d + 1) ≤ _
  unfold C D at h
  linear_combination h

variable {d : ℕ} {f : Cell d → ℝ} {M : ℝ}

private abbrev Neighbor (d : ℕ) := Fin d → Icc (-1 : ℤ) 1

private def neighboringCell (x : Cell d) (a : Neighbor d) : Set (Cell d) :=
  (· + (fun j => ((⌊x j⌋ + (a j).val : ℤ) : ℝ))) '' univ.pi (fun _ => Ico (0 : ℝ) 1)

private theorem neighboringCell_integral
    (hp : ∀ b : Fin d → ℤ, Function.Periodic f (fun j => (b j : ℝ)))
    (hi : Integrable f (torusVolume d)) (x : Cell d) (a : Neighbor d) :
    MeasurableSet (neighboringCell x a) ∧ IntegrableOn f (neighboringCell x a) volume ∧
    (∫ y in neighboringCell x a, f y) = ∫ y, f y ∂torusVolume d := by
  let b := fun j => ⌊x j⌋ + (a j).val
  let v := fun j => (b j : ℝ)
  let S := univ.pi (fun _ : Fin d => Ico (0 : ℝ) 1)
  have he : MeasurableEmbedding (· + v) :=
    (Homeomorph.addRight v).isClosedEmbedding.measurableEmbedding
  have ht := (measurePreserving_add_right volume v).restrict_image_emb he S
  have heq : f ∘ (· + v) = f := funext (hp b)
  have hS : MeasurableSet S := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  refine ⟨he.measurableSet_image' hS, (ht.integrable_comp_emb he).mp ?_, ?_⟩
  · rw [heq]
    exact hi
  · exact (ht.integral_comp he f).symm.trans
      (congrArg (fun g : Cell d → ℝ => ∫ y, g y ∂torusVolume d) heq)

private theorem neighboringCell_cover (x : Cell d) :
    Metric.ball x 1 ⊆ ⋃ a : Neighbor d, neighboringCell x a := by
  intro y hy
  have h (j : Fin d) : ⌊y j⌋ - ⌊x j⌋ ∈ Icc (-1 : ℤ) 1 := by
    have hj := (norm_le_pi_norm (y - x) j).trans_lt (show ‖y - x‖ < 1 by
      rw [← dist_eq_norm]; exact hy)
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt] at hj
    have hl := Int.floor_mono (show x j - 1 ≤ y j by linarith)
    have hu := Int.floor_mono (show y j ≤ x j + 1 by linarith)
    rw [Int.floor_sub_one] at hl
    rw [Int.floor_add_one] at hu
    exact ⟨by omega, by omega⟩
  let a : Neighbor d := fun j => ⟨_, h j⟩
  refine mem_iUnion.mpr ⟨a, (fun j => Int.fract (y j)), ?_, ?_⟩
  · exact fun j _ => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  · funext j
    simp only [Pi.add_apply, a, add_sub_cancel, Int.fract, sub_add_cancel]

/-- A periodic, cell-integrable function is locally integrable on the full space. -/
theorem periodic_locallyIntegrable
    (hp : ∀ b : Fin d → ℤ, Function.Periodic f (fun j => (b j : ℝ)))
    (hi : Integrable f (torusVolume d)) : LocallyIntegrable f volume := by
  intro x
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one,
    IntegrableOn.mono_set ?_ (neighboringCell_cover x)⟩
  exact integrableOn_finite_iUnion.mpr fun a => (neighboringCell_integral hp hi x a).2.1

/-- The same local integrability follows from a single Sobolev exponent. -/
theorem periodic_locallyIntegrable_of_pow (hm : Measurable f)
    (hp : ∀ b : Fin d → ℤ, Function.Periodic f (fun j => (b j : ℝ)))
    (hi : Integrable (fun x => |f x| ^ (d + 1)) (torusVolume d)) :
    LocallyIntegrable f volume := by
  apply periodic_locallyIntegrable hp
  refine ((integrable_const (1 : ℝ)).add hi).mono' hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  change ‖f x‖ ≤ 1 + |f x| ^ (d + 1)
  rw [Real.norm_eq_abs]
  rcases le_total |f x| 1 with h | h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  · exact (le_self_pow₀ h (Nat.succ_ne_zero d)).trans (le_add_of_nonneg_left zero_le_one)

private theorem bump_height (m : ℕ) (y : Cell d) :
    (smallBump (Cell d) m).normed volume y ≤ (m + 1 : ℝ) ^ d := by
  let φ := smallBump (Cell d) m
  refine (φ.normed_le_div_measure_closedBall_rIn volume y).trans_eq ?_
  rw [Measure.real, Real.volume_pi_closedBall _ φ.rIn_pos.le, Fintype.card_fin,
    ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg zero_le_two φ.rIn_pos.le) _)]
  change 1 / (2 * (1 / ((m : ℝ) + 1) / 2)) ^ d = _
  rw [mul_div_cancel₀ _ (show (2 : ℝ) ≠ 0 by norm_num)]
  simp only [one_div, inv_pow, inv_inv]

private theorem smoothSeq_nonneg_upper (hn : ∀ x, 0 ≤ f x)
    (hp : ∀ b : Fin d → ℤ, Function.Periodic f (fun j => (b j : ℝ)))
    (hi : Integrable f (torusVolume d)) (m : ℕ) (x : Cell d) :
    smoothSeq volume f m x ≤ (m + 1 : ℝ) ^ d * (3 ^ d * ∫ y, f y ∂torusVolume d) := by
  let φ := smallBump (Cell d) m
  let g := fun a => (neighboringCell x a).indicator f
  have h (a : Neighbor d) := neighboringCell_integral hp hi x a
  have hg (a) (_ : a ∈ Finset.univ) : Integrable (g a) volume :=
    (h a).2.1.integrable_indicator (h a).1
  have hgn (a y) : 0 ≤ g a y := indicator_nonneg (fun z _ => hn z) y
  rw [smoothSeq, mollify, convolution_eq_swap]
  simp only [lsmul_apply, smul_eq_mul]
  refine (integral_mono_of_nonneg (ae_of_all _ fun y => mul_nonneg (φ.nonneg_normed _) (hn y))
    ((integrable_finset_sum Finset.univ hg).const_mul ((m + 1 : ℝ) ^ d)) ?_).trans_eq ?_
  · refine ae_of_all _ fun y => ?_
    change φ.normed volume (x - y) * f y ≤ (m + 1 : ℝ) ^ d * ∑ a, g a y
    by_cases hy : φ.normed volume (x - y) = 0
    · rw [hy, zero_mul]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => hgn a y)
    have hball : x - y ∈ Metric.ball 0 φ.rOut :=
      φ.support_normed_eq (μ := volume) ▸ (show x - y ∈ Function.support (φ.normed volume) from hy)
    have hr : φ.rOut ≤ 1 := by
      change 1 / ((m : ℝ) + 1) ≤ 1
      exact (div_le_iff₀ (by positivity)).mpr (by simp)
    have hyx : y ∈ Metric.ball x 1 := by
      rw [Metric.mem_ball, dist_comm, dist_eq_norm]
      exact (mem_ball_zero_iff.mp hball).trans_le hr
    obtain ⟨a, ha⟩ := mem_iUnion.mp (neighboringCell_cover x hyx)
    refine mul_le_mul (bump_height m (x - y)) ?_ (hn y) (by positivity)
    exact (indicator_of_mem ha f).symm.trans_le
      (Finset.single_le_sum (f := fun i => g i y) (fun i _ => hgn i y) (Finset.mem_univ a))
  · rw [integral_const_mul, integral_finset_sum Finset.univ hg]
    have hval (a) : (∫ y, g a y) = ∫ y, f y ∂torusVolume d :=
      (integral_indicator (h a).1).trans (h a).2.2
    have hcard : Fintype.card (Icc (-1 : ℤ) 1) = 3 := by decide
    simp [hval, Neighbor, hcard]

/-- Three neighboring cells per coordinate suffice, with exponent larger
than the dimension. The same factor works in every dimension. -/
noncomputable def sobolevAverageConstant (_d : ℕ) (M : ℝ) : ℝ := 3 * |M|

theorem sobolevAverageConstant_nonneg (d : ℕ) (M : ℝ) : 0 ≤ sobolevAverageConstant d M :=
  mul_nonneg (by norm_num) (abs_nonneg M)

/-- Quantitative `L^(d+1)` to pointwise bound at dyadic scales. -/
theorem smoothSeq_dyadic_bound (hM : 0 ≤ M) (hm : Measurable f)
    (hp : ∀ b : Fin d → ℤ, Function.Periodic f (fun j => (b j : ℝ)))
    (hi : Integrable (fun x => |f x| ^ (d + 1)) (torusVolume d))
    (hb : (∫ x, |f x| ^ (d + 1) ∂torusVolume d) ≤ M ^ (d + 1))
    (n : ℕ) (x : Cell d) :
    ‖smoothSeq volume f (2 ^ ((d + 1) * n) - 1) x‖ ≤
      sobolevAverageConstant d M * (2 : ℝ) ^ (d * n) := by
  let m := 2 ^ ((d + 1) * n) - 1
  let φ := smallBump (Cell d) m
  let g := fun y => |f y| ^ (d + 1)
  have hgp (b : Fin d → ℤ) : Function.Periodic g (fun j => (b j : ℝ)) := by
    intro y
    unfold g
    rw [hp b y]
  have hgn (y) : 0 ≤ g y := pow_nonneg (abs_nonneg _) _
  have hw (u : Cell d → ℝ) (hu : LocallyIntegrable u volume) :
      Integrable (fun y => φ.normed volume y * u (x - y)) volume :=
    φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) φ.continuous_normed hu x
  have hj : |smoothSeq volume f m x| ^ (d + 1) ≤ smoothSeq volume g m x :=
    abs_integral_pow_le (f := fun y => f (x - y)) d φ.nonneg_normed φ.integrable_normed
      φ.integral_normed (hw f (periodic_locallyIntegrable_of_pow hm hp hi))
      (hw g (periodic_locallyIntegrable hgp hi))
  have he : (m + 1 : ℝ) ^ d = ((2 : ℝ) ^ (d * n)) ^ (d + 1) := by
    have hm1 : 1 ≤ (2 : ℕ) ^ ((d + 1) * n) := Nat.one_le_pow _ _ (by decide)
    unfold m
    rw [Nat.cast_sub hm1, Nat.cast_one, sub_add_cancel, Nat.cast_pow, Nat.cast_ofNat,
      ← pow_mul, ← pow_mul]
    congr 1
    ring
  rw [Real.norm_eq_abs, sobolevAverageConstant, abs_of_nonneg hM]
  apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero d) (by positivity)
  refine hj.trans ((smoothSeq_nonneg_upper hgn hgp hi m x).trans ?_)
  rw [he, mul_pow, mul_pow, mul_comm (_ * _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.le_succ d)) hb
    (integral_nonneg hgn) (by positivity)

end JabinWang
