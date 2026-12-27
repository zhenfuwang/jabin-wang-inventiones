import JabinWang.FluidMaximumPoint

/-!
# Maximum principle for periodic transport and diffusion at nonnegative viscosity
-/

namespace JabinWang
namespace Fluid

open MeasureTheory Set Filter SquareGreen
open scoped ContDiff Topology

noncomputable section

variable {f g : Scalar} {u : Velocity} {σ t : ℝ} {z : Point}


variable {T B : ℝ} {p : Scalar}

/-- Optimize on a compact cell and use the lattice to cover every lift. -/
theorem Smooth.maximum_point (hf : Smooth f) (hT : 0 ≤ T) (ε : ℝ) :
    ∃ s ∈ Icc 0 T, ∃ y, ∀ t ∈ Icc 0 T, ∀ x,
      f (t,x) - ε * t ≤ f (s,y) - ε * s := by
  let g := fun z : Point => f z - ε * z.1
  have hg : Continuous g := hf.1.continuous.sub (continuous_const.mul continuous_fst)
  have hc := (isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
    (isCompact_Icc (a := (0 : Cell 2)) (b := 1))
  obtain ⟨⟨s,y⟩,hsy,hm⟩ := hc.exists_isMaxOn
    ⟨(0,0),left_mem_Icc.mpr hT,left_mem_Icc.mpr zero_le_one⟩ hg.continuousOn
  refine ⟨s,hsy.1,y,fun t ht x => ?_⟩
  let u : Cell 2 := fun j => Int.fract (x j)
  have hu : u ∈ Icc (0 : Cell 2) 1 :=
    ⟨fun _ => Int.fract_nonneg _, fun _ => (Int.fract_lt_one _).le⟩
  have he : (t,u) + (0,fun j => (⌊x j⌋ : ℝ)) = (t,x) := by
    ext j
    · simp
    · simp only [Prod.snd_add,u,Pi.add_apply,Int.fract,sub_add_cancel]
  have hp := hf.2 (fun j => ⌊x j⌋) (t,u)
  rw [he] at hp
  rw [hp]
  exact hm (show (t,u) ∈ Icc 0 T ×ˢ Icc (0 : Cell 2) 1 from ⟨ht,hu⟩)

/-- The advecting velocity need not be divergence-free. The same
argument works for Euler transport and for positive diffusion. -/
theorem Smooth.maximum (hf : Smooth f) (hσ : 0 ≤ σ)
    (he : ∀ s ∈ Icc 0 T, ∀ y, imbalance u σ f (s,y) = 0)
    (hb : ∀ x, f (0,x) ≤ B) (ht : t ∈ Icc 0 T) (x : Cell 2) : f (t,x) ≤ B := by
  by_contra! hx
  let ε := (f (t,x) - B) / (t+1)
  have ht' := ht.1
  have hε : 0 < ε := div_pos (sub_pos.mpr hx) (by positivity)
  have hh : ε * (t+1) = f (t,x) - B := div_mul_cancel₀ _ (by positivity)
  obtain ⟨s,hs,y,hm⟩ := hf.maximum_point (ht.1.trans ht.2) ε
  have hpos : 0 < s := by
    rcases hs.1.eq_or_lt with h | h
    · subst s
      have hi := hm t ht x
      rw [mul_zero,sub_zero] at hi
      linarith [hb y]
    exact h
  have hd : HasDerivAt (fun r => f (r,y) - ε * r) (dt f (s,y) - ε) s := by
    simpa only [mul_one] using (hf.time s y).sub ((hasDerivAt_id' s).const_mul ε)
  have htime := maximum_time (fun r hr => hm r ⟨hr.1,hr.2.trans hs.2⟩ y) hpos hd
  have hspace := hf.dt_nonpos hσ (he s hs y)
    (fun z => (sub_le_sub_iff_right _).mp (hm s hs z))
  linarith

theorem Smooth.imbalance_smul (hf : Smooth f) (a : ℝ) (u : Velocity) (σ : ℝ) :
    imbalance u σ (a • f) = a • imbalance u σ f := by
  funext z
  simp only [imbalance,dt,transport,laplace,dx,dy,hf.D_smul,(hf.derivative _).D_smul,
    Pi.sub_apply,Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem Smooth.abs_bound (hf : Smooth f) (hσ : 0 ≤ σ)
    (he : ∀ s ∈ Icc 0 T, ∀ y, imbalance u σ f (s,y) = 0)
    (hb : ∀ x, |f (0,x)| ≤ B) (ht : t ∈ Icc 0 T) (x : Cell 2) : |f (t,x)| ≤ B := by
  have hl := (hf.smul (-1)).maximum (u := u) (B := B) hσ (T := T)
    (fun s hs y => by rw [hf.imbalance_smul,Pi.smul_apply,he s hs y,smul_zero])
    (fun z => by simpa using neg_le.mp (abs_le.mp (hb z)).1) ht x
  rw [Pi.smul_apply,smul_eq_mul,neg_one_mul] at hl
  exact abs_le.mpr ⟨neg_le.mp hl,hf.maximum hσ he (fun z => (abs_le.mp (hb z)).2) ht x⟩

theorem Equation5.curl_bound (he : Equation5 u p σ T) (hu : SmoothVelocity u)
    (hp : Smooth p) (hσ : 0 ≤ σ) (hb : ∀ x, |curl u (0,x)| ≤ B)
    (ht : t ∈ Icc 0 T) (x : Cell 2) : |curl u (t,x)| ≤ B :=
  hu.smooth_curl.abs_bound hσ (fun _ hs => he.vorticity hu hp hs) hb ht x

end

end Fluid

end JabinWang
