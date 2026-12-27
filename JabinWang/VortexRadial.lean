import JabinWang.VortexSymmetry

/-!
# Smooth radial corrections

Multiplying the rotated displacement by a smooth function of squared
radius preserves incompressibility. The normal traces coincide on the
faces because changing the sign of the normal coordinate preserves
both the squared radius and the transverse coordinate.
-/

namespace JabinWang.Vortex
open MeasureTheory

variable {b : ℝ → ℝ}

theorem radial_regular (hb : ContDiff ℝ 1 b) (i : Fin 2) :
    ContDiff ℝ 1 (rotatedRadial b i) := by
  unfold rotatedRadial squareRadius
  fun_prop

theorem rotatedRadial_normal (b : ℝ → ℝ) (i : Fin 2) (y : Cell 1) :
    rotatedRadial b i (i.insertNth (α := fun _ => ℝ) (-(1 / 2)) y) =
      rotatedRadial b i (i.insertNth (α := fun _ => ℝ) (1 / 2) y) := by
  obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq (other_ne i)
  simp only [rotatedRadial, radius_split i, ← hl, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, neg_sq]

theorem radius_partial (i : Fin 2) (x : Cell 2) :
    cellPartial i squareRadius x = 2 * x i := by
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) x
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) x
  have hd := (h0.mul h0).add (h1.mul h1)
  rw [cellPartial, show squareRadius = (((fun f : Cell 2 => f 0) * fun f => f 0) + (fun f => f 1) * fun f => f 1) by funext y; simp [squareRadius, sq], hd.fderiv]
  fin_cases i <;> simp [two_mul]

theorem rotatedRadial_partial (hb : ContDiff ℝ 1 b) (i : Fin 2) (x : Cell 2) :
    cellPartial i (rotatedRadial b i) x =
      rotation i * x (other i) * (deriv b (squareRadius x) * (2 * x i)) := by
  have hr : DifferentiableAt ℝ squareRadius x := by unfold squareRadius; fun_prop
  have hg := ((hb.differentiable le_rfl (squareRadius x)).hasDerivAt).comp_hasFDerivAt x hr.hasFDerivAt
  have he := ((hasFDerivAt_apply (𝕜 := ℝ) (other i) x).const_mul (rotation i)).mul hg
  rw [cellPartial, show fderiv ℝ (rotatedRadial b i) x = _ from he.fderiv]
  have hs : fderiv ℝ squareRadius x (Pi.single i 1) = 2 * x i := radius_partial i x
  simp [other_ne, hs, smul_eq_mul]

theorem radial_correction (hb : ContDiff ℝ 1 b) : Correction (rotatedRadial b) := by
  refine ⟨radial_regular hb, rotatedRadial_normal b, fun x _ => ?_,
    fun i => rotatedRadial_mean i (lift_integrable (radial_regular hb i).continuous)⟩
  simp [Fin.sum_univ_two, rotatedRadial_partial hb, rotation, other]
  ring

end JabinWang.Vortex
