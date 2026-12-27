import JabinWang.GreenSquare

/-!
# The smooth square correction and the exact periodic Biot–Savart field
-/

namespace JabinWang
namespace SquareGreen

open Complex Filter Set
open Vortex MeasureTheory
open scoped Topology Real ContDiff

noncomputable section

variable {x : Cell 2} {z : ℂ} {s : ℝ}

/-- The pair (Im, Re) takes the complex reciprocal to the rotated radial field. -/
def component (i : Fin 2) : ℂ →L[ℝ] ℝ := if i = 0 then imCLM else reCLM

@[simp] theorem component_zero (z : ℂ) : component 0 z = z.im := rfl

@[simp] theorem component_one (z : ℂ) : component 1 z = z.re := rfl

def singular (i : Fin 2) (x : Cell 2) : ℝ := component i (coord x)⁻¹

theorem singular_eq (i : Fin 2) (x : Cell 2) :
    singular i x = rotation i * (x (other i) / squareRadius x) := by
  fin_cases i <;> simp [singular, inv_im, inv_re, ← coord_sq, Complex.sq_norm,
    rotation, other, neg_div]

/-- Only the extension of the regular part outside the square uses a cutoff. -/
def collar : ContDiffBump (0 : ℝ) := ⟨51/100, 54/100, by norm_num, by norm_num⟩

def localPart (α : ℝ) (i : Fin 2) (x : Cell 2) :=
  α * component i (regular (coord x) + background (coord x))

def correction (α : ℝ) (i : Fin 2) (x : Cell 2) : ℝ :=
  collar (squareRadius x) * localPart α i x

theorem correction_smooth (α : ℝ) (i : Fin 2) : ContDiff ℝ ∞ (correction α i) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : ‖coord x‖ < 3/4
  · have hd := (regular_smooth h).add background_smooth.contDiffAt
    have he : ContDiffAt ℝ ∞ (localPart α i) x :=
      contDiffAt_const.mul ((component i).contDiff.contDiffAt.comp x
        (hd.comp x coord_smooth.contDiffAt))
    exact (collar.contDiffAt.comp x (show ContDiffAt ℝ ∞ squareRadius x by
      unfold squareRadius; fun_prop)).mul he
  have hr : 54/100 < squareRadius x := by nlinarith [coord_sq x]
  apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
  filter_upwards [radius_continuous.continuousAt.eventually (lt_mem_nhds hr)] with y hy
  have hz : collar (squareRadius y) = 0 := by
    apply collar.zero_of_le_dist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (radius_nonneg _)]
    exact le_of_lt hy
  rw [correction, hz, zero_mul]

theorem correction_local (α : ℝ) (i : Fin 2) (hx : x ∈ square) :
    correction α i =ᶠ[𝓝 x] localPart α i := by
  filter_upwards [radius_continuous.continuousAt.eventually
    (gt_mem_nhds (small hx))] with y hy
  have he : collar (squareRadius y) = 1 := by
    apply collar.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (radius_nonneg _)]
    exact le_of_lt hy
  rw [correction, he, one_mul]

/-- A nonperiodic expression allowing differentiation up to either side of the square. -/
def field (α : ℝ) (i : Fin 2) (x : Cell 2) := α * singular i x + correction α i x

theorem field_eq (α : ℝ) (i : Fin 2) (hx : x ∈ square) :
    field α i x = α * component i (profile (coord x)) := by
  rw [field, (correction_local α i hx).eq_of_nhds, profile_split, map_add, mul_add]
  rfl

/-- The coefficient here is the coefficient of the pole. -/
def kernel (α : ℝ) := biotSavart α (correction α)

theorem kernel_lift (α : ℝ) (i : Fin 2) : kernel α i = lift (field α i) := by
  funext x
  simp only [kernel, biotSavart, Vortex.lift, field, singular_eq, velocity, radial]

theorem kernel_profile (α : ℝ) (i : Fin 2) (x : Cell 2) :
    kernel α i x = α * component i (periodicProfile x) := by
  rw [kernel_lift]
  exact field_eq α i (displacement_mem x)

theorem kernel_odd (α : ℝ) (i : Fin 2) (x : Cell 2) :
    kernel α i (-x) = -kernel α i x := by
  rw [kernel_profile, kernel_profile, periodicProfile_neg, map_neg, mul_neg]

theorem kernel_periodic (α : ℝ) (i : Fin 2) (b : Fin 2 → ℤ) :
    Function.Periodic (kernel α i) (fun j => (b j : ℝ)) :=
  (kernel_lift α i).symm ▸ lift_periodic _ b

theorem kernel_smooth (α : ℝ) (i : Fin 2) (hx : displacement x ≠ 0) :
    ContDiffAt ℝ ∞ (kernel α i) x := by
  rw [funext (kernel_profile α i)]
  exact contDiffAt_const.mul ((component i).contDiff.contDiffAt.comp x (periodicProfile_smooth hx))

theorem kernel_mean (α : ℝ) (i : Fin 2) : (∫ x, kernel α i x ∂torusVolume 2) = 0 := by
  have he := integral_cell_sub (kernel_periodic α i) 0
  simp only [zero_sub, kernel_odd, integral_neg] at he
  linarith

theorem correction_mean (α : ℝ) (i : Fin 2) :
    (∫ x, lift (correction α i) x ∂torusVolume 2) = 0 := by
  have hm := kernel_mean α i
  unfold kernel biotSavart at hm
  rwa [integral_add ((velocity_lines i).integrable.const_mul α)
    (lift_integrable (correction_smooth α i).continuous), integral_const_mul, velocity_mean,
    mul_zero, zero_add] at hm

/-- Coordinate sections with the transverse coordinate fixed. -/
def point (j : Fin 2) (y : Cell 1) (a : ℝ) : Cell 2 :=
  j.insertNth (α := fun _ => ℝ) a y

theorem point_transverse (j : Fin 2) (y : Cell 1) (a : ℝ) :
    point j y a (other j) = y 0 := by fin_cases j <;> rfl

@[simp] theorem point_axis (j : Fin 2) (y : Cell 1) (a : ℝ) :
    point j y a j = a := Fin.insertNth_apply_same _ _ _

theorem point_square (j : Fin 2) (y : Cell 1) (a : ℝ) :
    squareRadius (point j y a) = a ^ 2 + y 0 ^ 2 := by
  rw [radius_split j, point_transverse, point_axis]

theorem profile_faces (j : Fin 2) (y : Cell 1) :
    profile (coord (point j y (-(1/2)))) = profile (coord (point j y (1/2))) := by
  fin_cases j
  · change profile ((↑(-(1/2) : ℝ) : ℂ) + y 0 * I) =
      profile ((↑(1/2 : ℝ) : ℂ) + y 0 * I)
    rw [← profile_add_one ((↑(-(1/2) : ℝ) : ℂ) + y 0 * I)]
    congr 1
    push_cast
    ring
  change profile ((y 0 : ℂ) + ↑(-(1/2) : ℝ) * I) =
    profile ((y 0 : ℂ) + ↑(1/2 : ℝ) * I)
  have h := profile_add_I (z := (y 0 : ℂ) + ↑(-(1/2) : ℝ) * I)
    (by norm_num) (by norm_num)
  rw [← h]
  congr 1
  push_cast
  ring

theorem correction_normal (α : ℝ) (j : Fin 2) (y : Cell 1) :
    correction α j (point j y (-(1/2))) = correction α j (point j y (1/2)) := by
  have h := congrArg (component j) (profile_faces j y)
  have he (w : Cell 2) : component j (profile (coord w)) = singular j w +
      component j (regular (coord w) + background (coord w)) := by
    rw [profile_split, map_add]
    rfl
  simp only [he, singular_eq, point_square, point_transverse, neg_sq] at h
  rw [correction, correction, point_square, point_square, neg_sq, localPart, localPart,
    add_left_cancel h]

end

end SquareGreen

end JabinWang
