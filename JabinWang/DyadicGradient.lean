import JabinWang.TorusMeasure
import JabinWang.PeriodicSmoothing
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A dyadic estimate for weak partial derivatives

We use the sup norm on the coordinate space. At scale `2 ^ (-(d + 1) n)`,
the partial derivatives of the smoothed field may grow like `2 ^ (d n)`.
A comparison through the double convolution bounds the difference between
successive smoothings by a summable multiple of `2 ^ (-n)`.
-/

namespace JabinWang
open MeasureTheory Filter ContinuousLinearMap
open scoped ContDiff Convolution Topology

variable {d : ℕ} {f : Cell d → ℝ} {C : ℝ}

/-- The operator norm of a scalar derivative on the cell is bounded by
the sum of the coordinate bounds. -/
theorem lipschitz_of_partials (hC : 0 ≤ C) (hf : ContDiff ℝ ∞ f)
    (hb : ∀ j x, ‖fderiv ℝ f x (Pi.single j 1)‖ ≤ C) (x y : Cell d) :
    dist (f x) (f y) ≤ d * C * dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  refine (convex_univ : Convex ℝ (Set.univ : Set (Cell d))).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.differentiable (by simp) z) (fun z _ => ?_) (Set.mem_univ y) (Set.mem_univ x)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hv : ∑ j : Fin d, v j • (Pi.single j 1 : Cell d) = v := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    ‖fderiv ℝ f z v‖ = ‖∑ j : Fin d, v j • fderiv ℝ f z (Pi.single j 1)‖ := by
      conv_lhs => rw [← hv]
      simp only [map_sum, map_smul]
    _ ≤ ∑ _j : Fin d, ‖v‖ * C := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_smul]
      exact mul_le_mul (norm_le_pi_norm v j) (hb j z) (norm_nonneg _) (norm_nonneg _)
    _ = d * C * ‖v‖ := by simp [mul_comm, mul_left_comm, mul_assoc]

private theorem smooth_twice (hf : LocallyIntegrable f volume)
    (φ ψ : ContDiffBump (0 : Cell d)) (x : Cell d) :
    ((φ.normed volume ⋆[lsmul ℝ ℝ, volume] ψ.normed volume) ⋆[lsmul ℝ ℝ, volume] f) x =
      mollify volume φ (mollify volume ψ f) x := by
  have hφ : Continuous (φ.normed volume) := φ.continuous_normed
  have hψ : Continuous (ψ.normed volume) := ψ.continuous_normed
  have hφc : HasCompactSupport (φ.normed volume) := φ.hasCompactSupport_normed
  have hψc : HasCompactSupport (ψ.normed volume) := ψ.hasCompactSupport_normed
  refine convolution_assoc (lsmul ℝ ℝ) (lsmul ℝ ℝ) (lsmul ℝ ℝ) (lsmul ℝ ℝ)
    (by simp [mul_assoc]) hφ.aestronglyMeasurable hψ.aestronglyMeasurable
    hf.aestronglyMeasurable ?_ ?_ ?_
  · exact ae_of_all _ (hφc.convolutionExists_left _ hφ hψ.locallyIntegrable)
  · exact ae_of_all _ (hψc.norm.convolutionExists_left _ hψ.norm (fun y => (hf y).norm))
  · exact hφc.norm.convolutionExists_left _ hφ.norm
      (hψc.norm.continuous_convolution_left _ hψ.norm (fun y => (hf y).norm)).locallyIntegrable x

/-- Normalized bump regularizations commute on locally integrable fields. -/
theorem smoothSeq_comm (hf : LocallyIntegrable f volume) (n m : ℕ) (x : Cell d) :
    smoothSeq volume (smoothSeq volume f n) m x =
      smoothSeq volume (smoothSeq volume f m) n x := by
  unfold smoothSeq
  rw [← smooth_twice hf, ← smooth_twice hf]
  have he : (smallBump (Cell d) m).normed volume ⋆[lsmul ℝ ℝ, volume]
      (smallBump (Cell d) n).normed volume =
      (smallBump (Cell d) n).normed volume ⋆[lsmul ℝ ℝ, volume]
      (smallBump (Cell d) m).normed volume := by
    funext y
    rw [convolution_eq_swap, convolution_def]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  rw [he]

/-- The smoothing error is controlled by the outer radius for a Lipschitz field. -/
theorem smoothSeq_lipschitz_error (hC : 0 ≤ C) (hf : Continuous f)
    (hl : ∀ x y, dist (f x) (f y) ≤ C * dist x y) (n : ℕ) (x : Cell d) :
    dist (smoothSeq volume f n x) (f x) ≤ C * (smallBump (Cell d) n).rOut := by
  refine (smallBump (Cell d) n).dist_normed_convolution_le hf.aestronglyMeasurable
    (fun y hy => (hl y x).trans ?_)
  exact mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hy).le hC

/-- Index of the smoothing with outer radius `2 ^ (-(d + 1) * n)`. -/
def dyadicScale (d n : ℕ) := 2 ^ ((d + 1) * n) - 1

theorem dyadicScale_radius (d n : ℕ) :
    (smallBump (Cell d) (dyadicScale d n)).rOut = 1 / (2 : ℝ) ^ ((d + 1) * n) := by
  have h : 1 ≤ (2 : ℕ) ^ ((d + 1) * n) := Nat.one_le_pow _ _ (by decide)
  simp only [smallBump, dyadicScale, Nat.cast_sub h, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
    sub_add_cancel]

theorem dyadicScale_tendsto (d : ℕ) : Tendsto (dyadicScale d) atTop atTop := by
  refine tendsto_atTop_mono (f := fun n : ℕ => n) (fun n => ?_) tendsto_id
  change n ≤ 2 ^ ((d + 1) * n) - 1
  have h : n ≤ (d + 1) * n := by rw [Nat.add_mul, one_mul]; omega
  have h' := Nat.lt_two_pow_self (n := (d + 1) * n)
  omega

/-- Compare both scales with the same double convolution. Replacing the smaller
radius by the larger one leaves a geometric bound on this difference. -/
private theorem scale_step (hC : 0 ≤ C) (hf : LocallyIntegrable f volume)
    (hb : ∀ j n x, ‖fderiv ℝ (smoothSeq volume f (dyadicScale d n)) x (Pi.single j 1)‖
      ≤ C * (2 : ℝ) ^ (d * n)) (n : ℕ) (x : Cell d) :
    dist (smoothSeq volume f (dyadicScale d (n + 1)) x) (smoothSeq volume f (dyadicScale d n) x)
      ≤ d * C * (2 ^ d + 1) / 2 ^ n := by
  let F := fun m => smoothSeq volume f (dyadicScale d m)
  have hs (m) := smoothSeq_smooth hf (dyadicScale d m)
  have he (m k : ℕ) : dist (smoothSeq volume (F m) (dyadicScale d k) x) (F m x) ≤
      d * (C * (2 : ℝ) ^ (d * m)) * (1 / (2 : ℝ) ^ ((d + 1) * k)) := by
    rw [← dyadicScale_radius]
    exact smoothSeq_lipschitz_error (by positivity) (hs m).continuous
      (lipschitz_of_partials (by positivity) (hs m) (fun j => hb j m)) _ _
  have hn := he (n + 1) n
  have ho := he n (n + 1)
  unfold F at hn ho
  rw [smoothSeq_comm hf] at ho
  have hr : 1 / (2 : ℝ) ^ ((d + 1) * (n + 1)) ≤ 1 / (2 : ℝ) ^ ((d + 1) * n) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (Nat.le_succ n))
  refine (dist_triangle_left _ _ _).trans
    ((add_le_add hn (ho.trans (mul_le_mul_of_nonneg_left hr (by positivity)))).trans_eq ?_)
  rw [Nat.mul_succ d n, pow_add, Nat.add_mul d 1 n, one_mul, pow_add]
  field_simp

/-- Uniform bound obtained by summing the dyadic increments. -/
noncomputable def dyadicConstant (d : ℕ) (C : ℝ) : ℝ :=
  |C| + 2 * d * |C| * (2 ^ d + 1)

theorem dyadicConstant_nonneg (d : ℕ) (C : ℝ) : 0 ≤ dyadicConstant d C := by
  unfold dyadicConstant
  positivity

/-- Summable dyadic smoothing errors give an essential bound on a weakly
differentiable field. No choice of values on spatial null sets is required. -/
theorem ae_bound_of_dyadic {g : Fin d → Cell d → ℝ} (hC : 0 ≤ C)
    (hf : LocallyIntegrable f volume)
    (hw : ∀ j, WeakPartial volume f (g j) (Pi.single j 1))
    (h₀ : ∀ x, ‖smoothSeq volume f 0 x‖ ≤ C)
    (h : ∀ j n x, ‖smoothSeq volume (g j) (2 ^ ((d + 1) * n) - 1) x‖ ≤ C * (2 : ℝ) ^ (d * n)) :
    ∀ᵐ x ∂volume, ‖f x‖ ≤ dyadicConstant d C := by
  have hb (j n x) : ‖fderiv ℝ (smoothSeq volume f (dyadicScale d n)) x (Pi.single j 1)‖
      ≤ C * (2 : ℝ) ^ (d * n) := by
    rw [(hw j).smoothSeq hf]
    exact h j n x
  filter_upwards [smoothSeq_ae hf] with x hx
  let A := d * C * (2 ^ d + 1)
  have hA : 0 ≤ A := by unfold A; positivity
  let F := fun n => smoothSeq volume f (dyadicScale d n) x
  have htel (n : ℕ) : ‖F n‖ ≤ C + 2 * A - 2 * A / 2 ^ n := by
    induction n with
    | zero => simpa [F, dyadicScale] using h₀ x
    | succ n ih =>
      have hd : dist (F (n + 1)) (F n) ≤ A / 2 ^ n := scale_step hC hf hb n x
      have htri := dist_triangle (F (n + 1)) (F n) 0
      rw [dist_zero_right, dist_zero_right] at htri
      refine htri.trans ((add_le_add hd ih).trans_eq ?_)
      rw [pow_succ]
      ring
  apply le_of_tendsto (hx.comp (dyadicScale_tendsto d)).norm
  refine Eventually.of_forall fun n => (htel n).trans ?_
  rw [dyadicConstant, abs_of_nonneg hC, show 2 * d * C * (2 ^ d + 1) = 2 * A by unfold A; ring]
  exact sub_le_self _ (by positivity)

/-- The normalized convolution ignores changes on null sets. -/
theorem smoothSeq_bound_of_ae (hC : 0 ≤ C) (hf : ∀ᵐ x ∂volume, ‖f x‖ ≤ C)
    (n : ℕ) (x : Cell d) : ‖smoothSeq volume f n x‖ ≤ C := by
  let u := fun y => if ‖f y‖ ≤ C then f y else 0
  have hu (y) : ‖u y‖ ≤ C := by
    unfold u
    split
    · assumption
    · simpa using hC
  have he : smoothSeq volume f n x = smoothSeq volume u n x := by
    rw [smoothSeq, smoothSeq, mollify, mollify, convolution_eq_swap, convolution_eq_swap]
    refine integral_congr_ae ?_
    filter_upwards [hf] with y hy
    simp only [u, if_pos hy]
  rw [he]
  exact smoothSeq_bound hu n x

/-- If the weak partial derivatives are essentially bounded, all the
smoothings have the same Lipschitz constant. Their pointwise limit
represents the original field and retains that constant. -/
theorem exists_lipschitz_of_weak_bound {g : Fin d → Cell d → ℝ} (hC : 0 ≤ C)
    (hf : LocallyIntegrable f volume)
    (hw : ∀ j, WeakPartial volume f (g j) (Pi.single j 1))
    (hb : ∀ j, ∀ᵐ x ∂volume, ‖g j x‖ ≤ C) :
    ∃ u : Cell d → ℝ, u =ᵐ[volume] f ∧ ∀ x y, dist (u x) (u y) ≤ d * C * dist x y := by
  have hl (n : ℕ) := lipschitz_of_partials hC (smoothSeq_smooth hf n) fun j x => by
    rw [(hw j).smoothSeq hf]
    exact smoothSeq_bound_of_ae hC (hb j) n x
  let e := fun n => d * C * (smallBump (Cell d) n).rOut
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [mul_zero] using (smallBump_tendsto (Cell d)).const_mul (d * C)
  have hex (x : Cell d) : ∃ z, Tendsto (fun n => smoothSeq volume f n x) atTop (𝓝 z) := by
    have hd (n m : ℕ) : dist (smoothSeq volume (smoothSeq volume f n) m x)
        (smoothSeq volume f n x) ≤ e m :=
      smoothSeq_lipschitz_error (by positivity) (smoothSeq_smooth hf n).continuous (hl n) m x
    apply cauchySeq_tendsto_of_complete
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := (he.eventually (gt_mem_nhds (half_pos hε))).exists_forall_of_atTop
    refine ⟨N, fun m hm n hn => ?_⟩
    have hm' := hd m n
    rw [smoothSeq_comm hf] at hm'
    exact (dist_triangle_left _ _ _).trans_lt
      ((add_lt_add (hm'.trans_lt (hN n hn)) ((hd n m).trans_lt (hN m hm))).trans_eq (add_halves ε))
  choose u hu using hex
  refine ⟨u, ?_, fun x y => le_of_tendsto ((hu x).dist (hu y))
    (Eventually.of_forall fun n => hl n x y)⟩
  filter_upwards [smoothSeq_ae hf] with x hx
  exact tendsto_nhds_unique (hu x) hx

end JabinWang
