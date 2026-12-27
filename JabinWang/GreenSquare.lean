import JabinWang.GreenProfile
import JabinWang.VortexSmooth
import JabinWang.CellShift

/-!
# The velocity on the centered square, including both sides of each seam
-/

namespace JabinWang
namespace SquareGreen

open Complex Filter Set
open Vortex MeasureTheory
open scoped Topology Real ContDiff

noncomputable section

variable {x : Cell 2} {z : ℂ} {s : ℝ}

/-- The closed square used for all face calculations. -/
def square : Set (Cell 2) := Icc (fun _ => -(1 / 2)) (fun _ => 1 / 2)

/-- Complex coordinates, with the first real axis horizontal. -/
def coord (x : Cell 2) : ℂ := (x 0 : ℂ) + (x 1 : ℂ) * I

@[simp] theorem coord_re (x : Cell 2) : (coord x).re = x 0 := by simp [coord]

@[simp] theorem coord_im (x : Cell 2) : (coord x).im = x 1 := by simp [coord]

theorem coord_sq (x : Cell 2) : ‖coord x‖ ^ 2 = squareRadius x := by
  rw [Complex.sq_norm, normSq_apply, coord_re, coord_im, squareRadius, sq, sq]

theorem coord_smooth : ContDiff ℝ ∞ coord := by
  change ContDiff ℝ ∞ (fun x : Cell 2 => ofRealCLM (x 0) + ofRealCLM (x 1) * I)
  fun_prop

theorem small (hx : x ∈ square) : squareRadius x < 51/100 := by
  have h (i : Fin 2) : x i ^ 2 ≤ 1/4 := by
    have hl : -(1/2) ≤ x i := hx.1 i
    have hr : x i ≤ 1/2 := hx.2 i
    nlinarith
  unfold squareRadius
  linarith [h 0, h 1]

theorem near_square (hx : x ∈ square) : ‖coord x‖ < 3/4 := by
  nlinarith [coord_sq x, small hx]

private theorem centered_cases (hs : |s| < 3/4) :
    centered s = s ∨ centered s = s + 1 ∨ centered s = s - 1 := by
  obtain ⟨a,b⟩ := abs_lt.mp hs
  by_cases hl : s < -(1/2)
  · right; left
    exact (centered_one s).symm.trans (centered_eq ⟨by linarith, by linarith⟩)
  by_cases hr : s < 1/2
  · exact Or.inl (centered_eq ⟨not_lt.mp hl, hr⟩)
  right; right
  exact (centered_one.sub_eq s).symm.trans (centered_eq ⟨by linarith, by linarith⟩)

theorem profile_sub_one (z : ℂ) : profile (z - 1) = profile z := by
  simpa using (profile_add_one (z - 1)).symm

private theorem centerHorizontal (a : ℝ) (hs : |s| < 3/4) :
    profile ((centered s : ℂ) + a * I) = profile ((s : ℂ) + a * I) := by
  rcases centered_cases hs with h|h|h
  · rw [h]
  · rw [h, ofReal_add, ofReal_one, add_right_comm, profile_add_one]
  rw [h, ofReal_sub, ofReal_one, sub_add_eq_add_sub, profile_sub_one]

private theorem centerVertical (a : ℝ) (hs : |s| < 3/4) :
    profile ((a : ℂ) + centered s * I) = profile ((a : ℂ) + s * I) := by
  have hm := centered_mem s
  rcases centered_cases hs with h|h|h
  · rw [h]
  · rw [h] at hm ⊢
    rw [ofReal_add, ofReal_one, add_mul, one_mul, ← add_assoc]
    exact profile_add_I (by simp; linarith [(abs_lt.mp hs).1]) (by simp; linarith [hm.2])
  rw [h] at hm ⊢
  have he := profile_add_I (z := (a : ℂ) + ↑(s - 1 : ℝ) * I)
    (by simp; linarith [hm.1]) (by simp; linarith [(abs_lt.mp hs).2])
  rw [show (a : ℂ) + ↑(s - 1 : ℝ) * I + I = (a : ℂ) + s * I by push_cast; ring] at he
  exact he.symm

theorem profile_centered (h : ∀ i, |x i| < 3/4) :
    profile (coord (displacement x)) = profile (coord x) :=
  (centerHorizontal _ (h 0)).trans (centerVertical _ (h 1))

theorem in_band (hx : x ∈ square) (i : Fin 2) : |x i| < 3/4 := by
  have hl : -(1 / 2) ≤ x i := hx.1 i
  have hr : x i ≤ 1 / 2 := hx.2 i
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- The periodic profile, assigned the symmetric value at each lattice point. -/
def periodicProfile (x : Cell 2) := profile (coord (displacement x))

theorem periodicProfile_neg (x : Cell 2) : periodicProfile (-x) = -periodicProfile x := by
  have hd : displacement (-displacement x) = displacement (-x) := by
    funext i
    change centered (-centered (x i)) = centered (-x i)
    rw [centered_sub (x i), neg_sub, sub_eq_neg_add, centered_periodic]
  have hs : ∀ i, |(-displacement x) i| < 3/4 := by
    intro i
    rw [Pi.neg_apply, abs_neg]
    exact in_band (displacement_mem x) i
  unfold periodicProfile
  rw [← hd, profile_centered hs, show coord (-displacement x) = -coord (displacement x) by
    apply Complex.ext <;> simp, profile_neg]

theorem background_smooth : ContDiff ℝ ∞ background := by
  change ContDiff ℝ ∞ (fun w : ℂ => 2 * (π : ℂ) * I * ofRealCLM (imCLM w))
  fun_prop

theorem regular_smooth (hz : ‖z‖ < 3/4) : ContDiffAt ℝ ∞ regular z :=
  ((analyticAt_regular hz).contDiffAt (n := ∞)).restrict_scalars ℝ

theorem profile_smooth (hz : ‖z‖ < 3/4) (hne : z ≠ 0) : ContDiffAt ℝ ∞ profile z := by
  rw [show profile = fun w => w⁻¹ + (regular w + background w) from funext profile_split]
  exact (contDiffAt_id.inv hne).add ((regular_smooth hz).add background_smooth.contDiffAt)

theorem periodicProfile_smooth (hx : displacement x ≠ 0) :
    ContDiffAt ℝ ∞ periodicProfile x := by
  let g (y : Cell 2) := y - x + displacement x
  have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
  have he : g x = displacement x := by simp [g]
  have hc : coord (g x) ≠ 0 := by
    rw [he]
    intro h
    apply hx
    funext i
    fin_cases i
    · simpa using congrArg Complex.re h
    · simpa using congrArg Complex.im h
  have hp := profile_smooth (he.symm ▸ near_square (displacement_mem x) :
    ‖coord (g x)‖ < 3/4) hc
  apply (hp.comp x (coord_smooth.comp hg).contDiffAt).congr_of_eventuallyEq
  have hy : ∀ᶠ y in 𝓝 x, ∀ i, |g y i| < 3/4 := by
    refine eventually_all.mpr fun i => ?_
    exact ((continuous_apply i).comp hg.continuous).abs.continuousAt.eventually
      (gt_mem_nhds (show |g x i| < 3/4 by rw [he]; exact in_band (displacement_mem x) i))
  filter_upwards [hy] with y h
  have hd : displacement (g y) = displacement y := funext fun i => centered_shift (x i) (y i)
  exact (congrArg (fun w => profile (coord w)) hd.symm).trans (profile_centered h)

end

end SquareGreen

end JabinWang
