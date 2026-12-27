import JabinWang.VorticityEquation
import JabinWang.SmoothCellAverage

/-!
# Space-time calculus for smooth fields on the two-torus
-/

namespace JabinWang
namespace Fluid

open MeasureTheory Set Filter SquareGreen
open scoped ContDiff Topology

noncomputable section

abbrev Point := ℝ × Cell 2
abbrev Scalar := Point → ℝ
abbrev Velocity := Fin 2 → Scalar

/-- Space periodicity is imposed on the full lift. Time is unrestricted. -/
def Smooth (f : Scalar) := ContDiff ℝ ∞ f ∧ SpacePeriodic f

def D (v : Point) (f : Scalar) : Scalar := fun z => fderiv ℝ f z v

abbrev dx := D (spaceAxis (0 : Fin 2))
abbrev dy := D (spaceAxis (1 : Fin 2))
abbrev dt := D (1,0)

def laplace (f : Scalar) : Scalar := dx (dx f) + dy (dy f)
def divergence (u : Velocity) : Scalar := dx (u 0) + dy (u 1)
def curl (u : Velocity) : Scalar := dx (u 1) - dy (u 0)
def transport (u : Velocity) (f : Scalar) : Scalar := u 0 * dx f + u 1 * dy f

def mean (f : Scalar) (t : ℝ) : ℝ := ∫ x, f (t,x) ∂torusVolume 2

variable {f g : Scalar} {t : ℝ}

namespace Smooth

theorem slice (hf : Smooth f) (t : ℝ) : PeriodicTest (fun x => f (t,x)) :=
  slice_test hf.1 hf.2 t

theorem differentiable (hf : Smooth f) : Differentiable ℝ f := hf.1.differentiable (by simp)

theorem constant (a : ℝ) : Smooth (fun _ => a) := ⟨contDiff_const, fun _ _ => rfl⟩

theorem add (hf : Smooth f) (hg : Smooth g) : Smooth (f + g) :=
  ⟨hf.1.add hg.1, fun b z => by simp only [Pi.add_apply, hf.2 b z, hg.2 b z]⟩

theorem sub (hf : Smooth f) (hg : Smooth g) : Smooth (f - g) :=
  ⟨hf.1.sub hg.1, fun b z => by simp only [Pi.sub_apply, hf.2 b z, hg.2 b z]⟩

theorem mul (hf : Smooth f) (hg : Smooth g) : Smooth (f * g) :=
  ⟨hf.1.mul hg.1, fun b z => by simp only [Pi.mul_apply, hf.2 b z, hg.2 b z]⟩

theorem smul (hf : Smooth f) (a : ℝ) : Smooth (a • f) :=
  (constant a).mul hf

theorem derivative (hf : Smooth f) (v : Point) : Smooth (D v f) := by
  refine ⟨(hf.1.fderiv_right (by simp)).clm_apply contDiff_const, fun b z => ?_⟩
  unfold D
  rw [← fderiv_comp_add_right, show (fun w => f (w + (0, fun i => (b i : ℝ)))) = f
    from funext (hf.2 b)]

theorem lap (hf : Smooth f) : Smooth (laplace f) :=
  ((hf.derivative _).derivative _).add ((hf.derivative _).derivative _)

theorem D_add (hf : Smooth f) (hg : Smooth g) (v : Point) :
    D v (f + g) = D v f + D v g := by
  funext z
  simp [D, fderiv_add (hf.differentiable z) (hg.differentiable z)]

theorem D_sub (hf : Smooth f) (hg : Smooth g) (v : Point) :
    D v (f - g) = D v f - D v g := by
  funext z
  simp [D, fderiv_sub (hf.differentiable z) (hg.differentiable z)]

theorem D_smul (hf : Smooth f) (v : Point) (a : ℝ) : D v (a • f) = a • D v f := by
  funext z
  rw [D, ((hf.differentiable z).hasFDerivAt.const_smul a).fderiv]
  rfl

theorem D_mul (hf : Smooth f) (hg : Smooth g) (v : Point) :
    D v (f * g) = D v f * g + f * D v g := by
  funext z
  simp [D, fderiv_mul (hf.differentiable z) (hg.differentiable z)]
  ring

theorem commute (hf : Smooth f) (v w : Point) : D v (D w f) = D w (D v f) := by
  funext z
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.1.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z
  have he (a b : Point) : D a (D b f) z = fderiv ℝ (fderiv ℝ f) z a b := by
    unfold D
    rw [fderiv_clm_apply hd (differentiableAt_const b)]
    simp
  rw [he, he]
  exact (hf.1.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top)).eq _ _

theorem space (hf : Smooth f) (j : Fin 2) (t : ℝ) (x : Cell 2) :
    cellPartial j (fun y => f (t,y)) x = D (spaceAxis j) f (t,x) := by
  have h := (hf.differentiable (t,x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
  rw [cellPartial, show fderiv ℝ (fun y => f (t,y)) x = _ from h.fderiv]
  rfl

theorem time (hf : Smooth f) (t : ℝ) (x : Cell 2) :
    HasDerivAt (fun s => f (s,x)) (dt f (t,x)) t :=
  (hf.differentiable (t,x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))

theorem mean_partial (hf : Smooth f) (j : Fin 2) (t : ℝ) :
    mean (D (spaceAxis j) f) t = 0 := by
  simpa only [mean, hf.space] using (hf.slice t).integral_partial j

end Smooth

end

end Fluid

end JabinWang
