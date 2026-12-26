import JabinWang.ScoreTranslation
import JabinWang.EntropyDual

/-!
# Integrating finite spatial powers against a particle marginal

Compare two successive regularizations through their common double
convolution. The score controls translations in expectation, while the
cell power controls the supremum of each regularization. Summing these
errors costs only the first moment of the score.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped Topology

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → Cell d} {u : Fin d → Ω → ℝ} {f : Cell d → ℝ} {M : ℝ}

/-- The coefficient of the score variation in the marginal estimate. -/
noncomputable def marginalCost (d : ℕ) (M : ℝ) : ℝ :=
  2 * sobolevAverageConstant d M * (2 ^ d + 1)

theorem marginalCost_nonneg (d : ℕ) (M : ℝ) : 0 ≤ marginalCost d M := by
  have := sobolevAverageConstant_nonneg d M
  unfold marginalCost
  positivity

namespace SpatialScore

private theorem dyadic_step (hs : SpatialScore μ X u) (hx : Measurable X)
    (hi : ∀ j, Integrable (u j) μ) (hl : LocallyIntegrable f volume)
    (hp : ∀ b : Fin d → ℤ, Function.Periodic f (fun j => (b j : ℝ)))
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ n x, ‖smoothSeq volume f (dyadicScale d n) x‖ ≤ C * (2 : ℝ) ^ (d * n))
    (n : ℕ) :
    dist (∫ z, smoothSeq volume f (dyadicScale d (n + 1)) (X z) ∂μ)
      (∫ z, smoothSeq volume f (dyadicScale d n) (X z) ∂μ) ≤
      scoreVariation μ u * C * (2 ^ d + 1) / 2 ^ n := by
  let F := fun m => smoothSeq volume f (dyadicScale d m)
  have hS := scoreVariation_nonneg μ u
  have he (m k : ℕ) :
      dist (∫ z, smoothSeq volume (F m) (dyadicScale d k) (X z) ∂μ)
        (∫ z, F m (X z) ∂μ) ≤
      scoreVariation μ u * (C * (2 : ℝ) ^ (d * m)) * (1 / (2 : ℝ) ^ ((d + 1) * k)) := by
    rw [← dyadicScale_radius]
    exact hs.smoothing_bound hx hi
      ⟨smoothSeq_smooth hl _, fun b => smoothSeq_periodic (hp b) _⟩ (hb m) _
  have hn := he (n + 1) n
  have ho := he n (n + 1)
  unfold F at hn ho
  simp_rw [smoothSeq_comm hl (dyadicScale d n) (dyadicScale d (n + 1))] at ho
  have hr : 1 / (2 : ℝ) ^ ((d + 1) * (n + 1)) ≤ 1 / (2 : ℝ) ^ ((d + 1) * n) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (Nat.le_succ n))
  refine (dist_triangle_left _ _ _).trans
    ((add_le_add hn (ho.trans (mul_le_mul_of_nonneg_left hr (by positivity)))).trans_eq ?_)
  rw [Nat.mul_succ d n, pow_add, Nat.add_mul d 1 n, one_mul, pow_add]
  field_simp

/-- An absolutely continuous marginal with an integrable score can
integrate any periodic nonnegative observable in cell L^(d+1). -/
theorem marginal_bound (hs : SpatialScore μ X u) (hx : Measurable X)
    (hac : ∀ {p : Cell d → Prop}, (∀ᵐ x ∂volume, p x) → ∀ᵐ z ∂μ, p (X z))
    (hi : ∀ j, Integrable (u j) μ) (hM : 0 ≤ M) (hm : Measurable f)
    (hp : ∀ b : Fin d → ℤ, Function.Periodic f (fun j => (b j : ℝ)))
    (hn : ∀ x, 0 ≤ f x) (hf : Integrable (fun x => |f x| ^ (d + 1)) (torusVolume d))
    (hb : (∫ x, |f x| ^ (d + 1) ∂torusVolume d) ≤ M ^ (d + 1)) :
    Integrable (fun z => f (X z)) μ ∧ (∫ z, f (X z) ∂μ) ≤
      sobolevAverageConstant d M + marginalCost d M * scoreVariation μ u := by
  let C := sobolevAverageConstant d M
  let A := scoreVariation μ u * C * (2 ^ d + 1)
  let F := fun n z => smoothSeq volume f (dyadicScale d n) (X z)
  have hC : 0 ≤ C := sobolevAverageConstant_nonneg d M
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg (scoreVariation_nonneg μ u) hC) (by positivity)
  have hl := periodic_locallyIntegrable_of_pow hm hp hf
  have hm' (n : ℕ) : Measurable (F n) := (smoothSeq_smooth hl _).continuous.measurable.comp hx
  have h (n : ℕ) (x) : ‖smoothSeq volume f (dyadicScale d n) x‖ ≤ C * 2 ^ (d * n) :=
    smoothSeq_dyadic_bound hM hm hp hf hb n x
  have hF (n : ℕ) : Integrable (F n) μ := Integrable.of_bound (hm' n).aestronglyMeasurable _
    (ae_of_all _ fun z => h n (X z))
  have htel (n : ℕ) : (∫ z, F n z ∂μ) ≤ C + 2 * A - 2 * A / 2 ^ n := by
    induction n with
    | zero =>
      have h₀ : (∫ z, F 0 z ∂μ) ≤ ∫ _z, C ∂μ :=
        integral_mono (hF 0) (integrable_const _) fun z =>
          (Real.le_norm_self _).trans (by simpa using h 0 (X z))
      simpa using h₀
    | succ n ih =>
      have hd : dist (∫ z, F (n + 1) z ∂μ) (∫ z, F n z ∂μ) ≤ A / 2 ^ n :=
        hs.dyadic_step hx hi hl hp hC h n
      rw [Real.dist_eq] at hd
      have he := (le_abs_self _).trans hd
      rw [pow_succ]
      linear_combination ih + he
  refine fatou_bound hF (fun n => ae_of_all _ fun z => ?_) (hm.comp hx)
    ((hac (smoothSeq_ae hl)).mono fun _ hz => hz.comp (dyadicScale_tendsto d)) (fun n => ?_)
  · exact integral_nonneg fun y => mul_nonneg
      ((smallBump (Cell d) (dyadicScale d n)).nonneg_normed (μ := volume) y) (hn (X z - y))
  · refine (htel n).trans ((sub_le_self _ (by positivity)).trans_eq ?_)
    unfold marginalCost A C
    ring

end SpatialScore
end JabinWang
