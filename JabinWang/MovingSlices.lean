import JabinWang.LawRelative

/-!
# Moving one-particle tests on configuration space

The sum of a smooth one-particle function over all particles is a smooth
periodic test of the full configuration. A spatial derivative in particle
`i` selects precisely the term indexed by `i`. This identifies both the
configuration gradient and Laplacian with the lifted one-particle data.
-/

namespace JabinWang
open Finset
open scoped ContDiff

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A time-dependent one-particle test summed over a configuration. -/
noncomputable def movingSum (N : ℕ) (f : ℝ × Cell d → ℝ)
    (z : ℝ × (Fin N → Cell d)) : ℝ :=
  ∑ i, f (z.1, z.2 i)

variable (N : ℕ) {f : ℝ × Cell d → ℝ}

theorem movingSum_smooth (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (movingSum N f) :=
  ContDiff.sum (s := univ) (f := fun i (z : ℝ × (Fin N → Cell d)) => f (z.1, z.2 i))
    fun i _ =>
    hf.comp (contDiff_fst.prodMk ((contDiff_apply ℝ (Cell d) i).comp contDiff_snd))

theorem movingSum_periodic (hp : SpacePeriodic f) :
    ∀ q (a : Fin N → Fin d → ℤ), Function.Periodic (fun x => movingSum N f (q, x))
      (fun i j => (a i j : ℝ)) := by
  intro q a x
  refine sum_congr rfl fun i _ => ?_
  simpa using hp (a i) (q, x i)

theorem movingSum_value (e : Fin d → E) (f : ℝ × Cell d → ℝ) (q : ℝ) (x : Fin N → Cell d) :
    movingSum N f (q, x) = ((classicalTest e f).lift N).value q x := rfl

theorem movingSum_dt (e : Fin d → E) (hf : ContDiff ℝ ∞ f) (q : ℝ) (x : Fin N → Cell d) :
    deriv (fun s => movingSum N f (s, x)) q = ((classicalTest e f).lift N).dt (q, x) := by
  have hd (i : Fin N) : HasDerivAt (fun s => f (s, x i)) (fderiv ℝ f (q, x i) (1, 0)) q := by
    have hline : HasDerivAt (fun s => (s, x i)) ((1, 0) : ℝ × Cell d) q :=
      (hasDerivAt_id' q).prodMk (hasDerivAt_const _ _)
    exact (hf.differentiable (by simp) (q, x i)).hasFDerivAt.comp_hasDerivAt q hline
  exact (HasDerivAt.fun_sum (u := univ) (fun i _ => hd i)).deriv

/-- Differentiation at fixed time keeps just the selected particle. -/
theorem movingSum_partial (hf : ContDiff ℝ ∞ f) (q : ℝ) (x : Fin N → Cell d)
    (i : Fin N) (j : Fin d) :
    jointPartial i j (fun y => movingSum N f (q, y)) x = spacePartial j f (q, x i) := by
  let g := fun l (y : Fin N → Cell d) => f (q, y l)
  have hd (l : Fin N) := (hf.differentiable (by simp) (q, x l)).hasFDerivAt.comp x
    ((hasFDerivAt_const (𝕜 := ℝ) q x).prodMk (hasFDerivAt_apply (𝕜 := ℝ) l x))
  have hg (l : Fin N) (_ : l ∈ univ) : DifferentiableAt ℝ (g l) x :=
    (hd l).differentiableAt
  change fderiv ℝ (fun y => ∑ l, g l y) x (Pi.single i (Pi.single j 1)) = _
  rw [fderiv_fun_sum hg, ContinuousLinearMap.sum_apply, sum_eq_single i]
  · exact joint_fixed_time_partial q i j hf x
  · intro l _ hli
    rw [show fderiv ℝ (g l) x = _ from (hd l).fderiv]
    simp [hli]
    exact (fderiv ℝ f (q, x l)).map_zero
  · simp

theorem movingSum_grad (e : Fin d → E) (hf : ContDiff ℝ ∞ f) (q : ℝ)
    (x : Fin N → Cell d) (i : Fin N) :
    (configurationTest e (fun y => movingSum N f (q, y))).grad i (q, x) =
      ((classicalTest e f).lift N).grad i (q, x) := by
  exact sum_congr (s₁ := univ) rfl fun j _ => congrArg (· • e j) (movingSum_partial N hf q x i j)

theorem movingSum_laplacian {e : Fin d → E} (he : Orthonormal ℝ e)
    (hf : ContDiff ℝ ∞ f) (q : ℝ) (x : Fin N → Cell d) :
    jointLaplacian (fun y => movingSum N f (q, y)) x =
      ∑ i, ∑ j : Fin d, (torusTests N e).hessian ((classicalTest e f).lift N)
        i (finProdFinEquiv (j, j)) (q, x) := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change jointPartial i j (jointPartial i j (fun y => movingSum N f (q, y))) x = _
  rw [funext (fun y => movingSum_partial N hf q y i j),
    joint_fixed_time_partial q i j (smooth_partial hf j), torusTests_hessian he]
  simp only [classicalTest, Function.comp_apply, timePosition, Equiv.symm_apply_apply]

end JabinWang
