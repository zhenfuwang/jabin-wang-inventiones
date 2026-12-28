import JabinWang.SkewClosed
import JabinWang.SkewClosure
import JabinWang.InviscidLift

/-!
# Lifting the scalar skew action and the diffusion to moving particle tests
-/

namespace JabinWang

open MeasureTheory Filter Inviscid
open Set (Icc Ioc Ico Ioo)
open Finset
open Existence (Config SpaceTime base region dx dx_moving moving_top)
open scoped RealInnerProductSpace ENNReal Topology

noncomputable section

namespace Skew

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q ρ : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s T σ τ c B C R G h : ℝ} {p a b : ℝ × Cell d → ℝ}
  {g : ℝ → Fin d → Cell d → ℝ} {u : ℕ → ℝ → Fin d → Cell d → ℝ}

variable {A : Potential d} {φ : SpaceTime N d → ℝ} {η : ℝ → ℝ}
  {K θ ξ β : ℝ}

variable {l : ℝ × Cell d → ℝ}

theorem current_lift (A : Potential d) (hl : Test l) (w : Fin N → SpaceTime N d → E)
    (e : Fin d → E) (s : ℝ) :
    current A w e (movingSum N l) s = gradientAction w e (A.flux 0 (testGradient l)) s := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => integral_congr_ae ?_
  filter_upwards with z
  simp only [entry,rotated,dx,movingSum_partial N hl.smooth,Potential.flux,Potential.act,
    zero_mul,zero_add]
  rfl

theorem trace_lift (hl : Test l) (he : Orthonormal ℝ e)
    [IsFiniteMeasure (particleLaw (base N d) q s)] :
    let μ := particleLaw (base N d) q s
    (∫ z, jointLaplacian (fun x => movingSum N l (z.1,x)) z.2 ∂μ) =
      testTrace μ ((torusTests N e).hessian ((classicalTest e l).lift N)) := by
  intro μ
  let H := (torusTests N e).hessian ((classicalTest e l).lift N)
  have hi (i : Fin N) (j : Fin d) (_ : j ∈ univ) :
      Integrable (H i (finProdFinEquiv (j,j))) μ := by
    apply continuous_particle_integrable
    have hc : Continuous (timePosition (X := Cell d) i) :=
      continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)
    unfold H
    rw [torusTests_hessian he]
    simp only [classicalTest,Equiv.symm_apply_apply]
    exact (smooth_partial (smooth_partial hl.smooth j) j).continuous.comp hc
  have hj (i : Fin N) (_ : i ∈ univ) := integrable_finset_sum _ (hi i)
  simp_rw [movingSum_laplacian N he hl.smooth]
  rw [integral_finset_sum _ hj]
  exact sum_congr rfl fun i _ => integral_finset_sum _ (hi i)

end Skew

end

end JabinWang
