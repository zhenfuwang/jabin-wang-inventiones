import JabinWang.JFA.PairedTesting

/-!
# The logarithmic chain rule for the kinetic equation

All derivatives are Fréchet derivatives on time and phase space. The
velocity Laplacian of the density is the velocity divergence of its
velocity gradient. A residual is kept for smooth approximations.
-/

namespace JabinWang.JFA

open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {d : ℕ}
  {q : Point V → ℝ} {G : Point V → V}

/-- A nonnegative smooth approximation and its velocity gradient. -/
structure SmoothProfile (q : Point V → ℝ) (G : Point V → V) : Prop where
  smooth : ContDiff ℝ ∞ q
  gradient : ContDiff ℝ ∞ G
  nonneg : ∀ u, 0 ≤ q u
  derivative : ∀ u v, fderiv ℝ q u (0,0,v) = ⟪G u,v⟫

def kineticResidual (e : OrthonormalBasis (Fin d) ℝ V)
    (a : ℝ → Phase V → V) (σ : ℝ) (q : Point V → ℝ) (G : Point V → V) (u : Point V) :=
  streaming q u + ⟪G u,a u.1 u.2⟫ - σ * divV e G u

def logTest (n : ℕ) (q : Point V → ℝ) (u : Point V) := Real.log (q u + level n)

def logGradient (n : ℕ) (q : Point V → ℝ) (G : Point V → V) (u : Point V) :=
  (q u + level n)⁻¹ • G u

namespace SmoothProfile
variable (h : SmoothProfile q G)
include h

theorem positive (n : ℕ) (u : Point V) : 0 < q u + level n :=
  add_pos_of_nonneg_of_pos (h.nonneg u) (level_pos n)

theorem smooth_log (n : ℕ) : ContDiff ℝ ∞ (logTest n q) :=
  (h.smooth.add contDiff_const).log (fun u => (h.positive n u).ne')

theorem smooth_logGradient (n : ℕ) : ContDiff ℝ ∞ (logGradient n q G) :=
  ((h.smooth.add contDiff_const).inv (fun u => (h.positive n u).ne')).smul h.gradient

theorem logTest_bound (n : ℕ) {B : ℝ} {u : Point V} (hb : q u ≤ B) :
    ‖logTest n q u‖ ≤ max |Real.log (level n)| |Real.log (B + 1)| :=
  abs_le_max_abs_abs (Real.log_le_log (level_pos n) (le_add_of_nonneg_left (h.nonneg u)))
    (Real.log_le_log (h.positive _ _) (add_le_add hb (level_le_one n)))

theorem logGradient_bound (n : ℕ) {B : ℝ} {u : Point V} (hb : ‖G u‖ ≤ B) :
    ‖logGradient n q G u‖ ≤ (level n)⁻¹ * B := by
  rw [logGradient,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (h.positive n u)).le]
  exact mul_le_mul (inv_anti₀ (level_pos n)
    (le_add_of_nonneg_left (h.nonneg u)))
    hb (norm_nonneg _) (inv_pos.mpr (level_pos n)).le

theorem unscale (n : ℕ) (u : Point V) :
    (q u + level n) • logGradient n q G u = G u :=
  smul_inv_smul₀ (h.positive n u).ne' _

theorem log_derivative (n : ℕ) (u v : Point V) :
    fderiv ℝ (logTest n q) u v = fderiv ℝ q u v / (q u + level n) := by
  have he := (((h.smooth.differentiable (by simp) u).hasFDerivAt.add_const (level n)).log
    (h.positive n u).ne').fderiv
  unfold logTest
  rw [he]
  simp [div_eq_inv_mul]

/-- Product rule for the weak velocity Laplacian in logarithmic form. -/
theorem laplacian (n : ℕ) (e : OrthonormalBasis (Fin d) ℝ V) (u : Point V) :
    divV e G u = (q u + level n) *
      (divV e (logGradient n q G) u + ‖logGradient n q G u‖ ^ 2) := by
  let L := logGradient n q G
  have hL : ContDiff ℝ ∞ L := h.smooth_logGradient n
  have hd (j : Fin d) : fderiv ℝ (fun z => ⟪e j,G z⟫) u (0,0,e j) =
      (q u + level n) * (fderiv ℝ (fun z => ⟪e j,L z⟫) u (0,0,e j) +
        ⟪L u,e j⟫ * ⟪e j,L u⟫) := by
    have hi : (fun z => ⟪e j,G z⟫) =
        (fun z => q z + level n) * (fun z => ⟪e j,L z⟫) := by
      funext z
      rw [Pi.mul_apply, ← real_inner_smul_right, h.unscale]
    have hh := ((h.smooth.differentiable (by simp) u).hasFDerivAt.add_const (level n)).mul
      (((contDiff_const (c := e j)).inner ℝ hL).differentiable (by simp) u).hasFDerivAt
    rw [hi,hh.fderiv,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply,smul_eq_mul,smul_eq_mul,h.derivative,
      ← h.unscale n u,real_inner_smul_left]
    change (q u + level n) * _ + ⟪e j,L u⟫ * ((q u + level n) * ⟪L u,e j⟫) = _
    ring
  unfold divV
  simp_rw [hd]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, e.sum_inner_mul_inner, real_inner_self_eq_norm_sq]

theorem material_identity (n : ℕ) (e : OrthonormalBasis (Fin d) ℝ V)
    (a : ℝ → Phase V → V) (τ σ : ℝ) (u : Point V) (b v : V) :
    let L := logGradient n q G
    fderiv ℝ (logTest n q) u (1,u.2.2,b - τ • v) -
        σ * (divV e L u + ⟪v,L u⟫) =
      ⟪L u,b - a u.1 u.2⟫ + crossDiff τ σ v (L u) +
        kineticResidual e a σ q G u / (q u + level n) := by
  dsimp only
  have hv : ((1,u.2.2,b - τ • v) : Point V) = (1,u.2.2,0) + (0,0,b - τ • v) := by
    simp
  rw [h.log_derivative,hv,map_add,h.derivative,kineticResidual,h.laplacian n,
    ← h.unscale n u]
  simp only [streaming, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
    crossDiff, real_inner_comm (logGradient n q G u) v]
  have hpos := h.positive n u
  field_simp
  ring

end SmoothProfile
end
end JabinWang.JFA
