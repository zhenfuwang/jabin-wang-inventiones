import Checks.StationaryDensity
import Checks.Uniform.Time
import JabinWang.Noninteracting

/-!
# Smooth time-dependent probability densities on configuration space

Extend the density and its spatial gradient by constant endpoint
values outside the observation interval. The original smooth expression
is used for all time derivatives on the interval.
-/

namespace JabinWang.Checks
open MeasureTheory Set Finset
open scoped RealInnerProductSpace ContDiff

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure MovingDensity (p : ℝ → (Fin N → Cell d) → ℝ) (t : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ (Function.uncurry p)
  slice : ∀ s ∈ Icc 0 t, StationaryDensity (p s)

namespace MovingDensity

variable {p : ℝ → (Fin N → Cell d) → ℝ} {t s : ℝ} {e : Fin d → E}

noncomputable def law (p : ℝ → (Fin N → Cell d) → ℝ) (t s : ℝ) := p (min t (max 0 s))

noncomputable def gradient (p : ℝ → (Fin N → Cell d) → ℝ) (e : Fin d → E) (t : ℝ)
    (i : Fin N) (z : ℝ × (Fin N → Cell d)) :=
  (configurationTest e (law p t z.1)).grad i z

theorem law_eq (p : ℝ → (Fin N → Cell d) → ℝ) (hs : s ∈ Icc 0 t) : law p t s = p s := by
  rw [law, max_eq_right hs.1, min_eq_right hs.2]

theorem density (h : MovingDensity p t) (ht : 0 ≤ t) (s : ℝ) : StationaryDensity (law p t s) :=
  h.slice _ ⟨le_min ht (le_max_left _ _), min_le_left _ _⟩

theorem continuous (h : MovingDensity p t) : Continuous (Function.uncurry (law p t)) :=
  h.smooth.continuous.comp ((continuous_const.min (continuous_const.max continuous_fst)).prodMk
    continuous_snd)

theorem partial_continuous (h : MovingDensity p t) (i : Fin N) (j : Fin d) :
    Continuous (fun z : ℝ × (Fin N → Cell d) => jointPartial i j (p z.1) z.2) := by
  have he (z : ℝ × (Fin N → Cell d)) : jointPartial i j (p z.1) z.2 =
      fderiv ℝ (Function.uncurry p) z (0, Pi.single i (Pi.single j 1)) := by
    have hd : HasFDerivAt (p z.1)
        ((fderiv ℝ (Function.uncurry p) z).comp
          (ContinuousLinearMap.inr ℝ ℝ (Fin N → Cell d))) z.2 :=
      HasFDerivAt.comp (𝕜 := ℝ) (f := fun y => (z.1, y)) (g := Function.uncurry p) z.2
        (h.smooth.differentiable (by simp) z).hasFDerivAt (hasFDerivAt_prodMk_right z.1 z.2)
    rw [jointPartial, hd.fderiv]
    rfl
  simp_rw [he]
  exact (h.smooth.continuous_fderiv (by simp)).clm_apply continuous_const

theorem grad_continuous (h : MovingDensity p t) (e : Fin d → E) (i : Fin N) :
    Continuous (gradient p e t i) := by
  change Continuous (fun z : ℝ × (Fin N → Cell d) =>
    ∑ j, jointPartial i j (law p t z.1) z.2 • e j)
  refine continuous_finset_sum _ fun j _ => ?_
  exact ((h.partial_continuous i j).comp
    ((continuous_const.min (continuous_const.max continuous_fst)).prodMk
      continuous_snd)).smul continuous_const

theorem time_continuous (h : MovingDensity p t) :
    Continuous (fun z : ℝ × (Fin N → Cell d) => deriv (fun u => p u z.2) z.1) := by
  have he (z : ℝ × (Fin N → Cell d)) :
      deriv (fun u => p u z.2) z.1 = fderiv ℝ (Function.uncurry p) z (1, 0) := by
    have hh : HasDerivAt (fun s => (s, z.2)) ((1, 0) : ℝ × (Fin N → Cell d)) z.1 :=
      (hasDerivAt_id' z.1).prodMk (hasDerivAt_const _ _)
    exact ((h.smooth.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.1 hh).deriv
  simp_rw [he]
  exact (h.smooth.continuous_fderiv (by simp)).clm_apply continuous_const

theorem time_deriv (h : MovingDensity p t) (x : Fin N → Cell d) (s : ℝ) :
    HasDerivAt (fun u => p u x) (deriv (fun u => p u x) s) s := by
  have hp : ContDiff ℝ ∞ (fun u => p u x) := h.smooth.comp (contDiff_id.prodMk contDiff_const)
  exact (hp.differentiable (by simp) s).hasDerivAt

theorem jointGradient (h : MovingDensity p t) (ht : 0 ≤ t) (he : Orthonormal ℝ e) (s : ℝ) :
    JointGradient (law p t) (gradient p e t) e s :=
  (h.density ht s).gradient he s

theorem integrable_time_cell {g : ℝ × (Fin N → Cell d) → ℝ} (hg : Continuous g) (s : ℝ) :
    Integrable g ((volume.restrict (Ioc 0 s)).prod (Measure.pi fun _ => torusVolume d)) := by
  let r := fun (_ : ℝ) (_ : Fin N → Cell d) => (1 : ℝ)
  let m := Measure.pi fun _ : Fin N => torusVolume d
  have he : particleLaw m r s = (volume.restrict (Ioc 0 s)).prod m := by
    simp [particleLaw, r]
  haveI : IsFiniteMeasure (particleLaw m r s) := by rw [he]; infer_instance
  rw [← he]
  exact continuous_particle_integrable hg

theorem fisher (h : MovingDensity p t) (ht : 0 ≤ t) (e : Fin d → E) (s : ℝ) :
    FisherData (law p t) (gradient p e t) s := by
  have hp (z : ℝ × (Fin N → Cell d)) := (h.density ht z.1).positive z.2
  exact ⟨fun i => (h.grad_continuous e i).aestronglyMeasurable,
    fun i => ae_of_all _ fun z hz => ((hp z).ne' hz).elim,
    fun i => integrable_time_cell (((h.grad_continuous e i).norm.pow 2).div h.continuous
      (fun z => (hp z).ne')) s⟩

end MovingDensity
end JabinWang.Checks
