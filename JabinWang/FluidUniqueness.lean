import JabinWang.FluidGalilean
import JabinWang.FluidNormalization
import JabinWang.VortexStability

/-!
# Uniqueness of smooth Navier–Stokes and Euler velocities by the particle limit
-/

namespace JabinWang
namespace Fluid

open MeasureTheory Set Filter SquareGreen
open scoped ContDiff Topology

noncomputable section

variable {f g : Scalar} {u : Velocity} {σ t : ℝ} {z : Point}


variable {p q : Scalar} {v : Velocity} {T a b τ : ℝ}

/-- Decreasing the normalization scale preserves both density bounds. -/
theorem normalized_smaller (hu : SmoothVelocity u) (ha : 0 < a) (hab : a ≤ b)
    (hr : SmoothReference (normalized u b) T (1/2))
    (hh : ∀ s ∈ Icc 0 T, ∀ y, normalized u b s y ≤ 3/2) :
    SmoothReference (normalized u a) T (1/2) ∧
      ∀ s ∈ Icc 0 T, ∀ y, normalized u a s y ≤ 3/2 := by
  have h (s : ℝ) (hs : s ∈ Icc 0 T) (y : Cell 2) :
      |a * curl u (s,y)| ≤ 1/2 := by
    have hl := hr.lower s hs y
    have hb := hh s hs y
    change 1/2 ≤ b * curl u (s,y) + 1 at hl
    change b * curl u (s,y) + 1 ≤ 3/2 at hb
    have he : |b * curl u (s,y)| ≤ 1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
    rw [abs_mul,abs_of_pos (ha.trans_le hab)] at he
    rw [abs_mul,abs_of_pos ha]
    exact (mul_le_mul_of_nonneg_right hab (abs_nonneg _)).trans he
  refine ⟨normalized_reference hu (fun s hs y => ?_),fun s hs y => ?_⟩
  · change 1/2 ≤ a * curl u (s,y) + 1
    linarith [(abs_le.mp (h s hs y)).1]
  change a * curl u (s,y) + 1 ≤ 3/2
  linarith [(abs_le.mp (h s hs y)).2]

theorem SmoothVelocity.common_scale (hu : SmoothVelocity u) (hv : SmoothVelocity v) (T : ℝ) :
    ∃ a : ℝ, 0 < a ∧
      (SmoothReference (normalized u a) T (1/2) ∧
        ∀ s ∈ Icc 0 T, ∀ y, normalized u a s y ≤ 3/2) ∧
      (SmoothReference (normalized v a) T (1/2) ∧
        ∀ s ∈ Icc 0 T, ∀ y, normalized v a s y ≤ 3/2) := by
  obtain ⟨a,ha,hr,hb⟩ := hu.choose_scale T
  obtain ⟨b,hb',hs,hc⟩ := hv.choose_scale T
  have hm := lt_min ha hb'
  exact ⟨min a b,hm,normalized_smaller hu hm (min_le_left _ _) hr hb,
    normalized_smaller hv hm (min_le_right _ _) hs hc⟩

theorem Equation5.unique_centered (he : Equation5 u p σ T) (he' : Equation5 v q σ T)
    (hu : SmoothVelocity u) (hv : SmoothVelocity v) (hp : Smooth p) (hq : Smooth q)
    (hT : 0 < T) (hσ : 0 ≤ σ)
    (hm : ∀ s ∈ Icc 0 T, ∀ j, mean (u j) s = 0)
    (hm' : ∀ s ∈ Icc 0 T, ∀ j, mean (v j) s = 0)
    (h0 : ∀ᵐ x ∂torusVolume 2, curl u (0,x) = curl v (0,x)) :
    ∀ t ∈ Icc 0 T, ∀ j x, u j (t,x) = v j (t,x) := by
  obtain ⟨a,ha,⟨hr,_⟩,⟨hs,_⟩⟩ := hu.common_scale hv T
  have hr' := he.normalized_equation hu hp hT hm ha
  have hs' := he'.normalized_equation hv hq hT hm' ha
  have hi : normalized u a 0 =ᵐ[torusVolume 2] normalized v a 0 :=
    h0.mono fun _ hx => congrArg (fun y => a * y + 1) hx
  have hl := hr'.unique hr hs (by norm_num) (by norm_num) hs' hT hσ hi
  intro t ht j x
  rw [← he.normalized_velocity hu ha ht (hm t ht) j x,
    ← he'.normalized_velocity hv ha ht (hm' t ht) j x,hl ht]

theorem Equation5.change_velocity (he : Equation5 u p σ T) (hu : SmoothVelocity u)
    (hv : SmoothVelocity v) (hT : 0 < T)
    (h : ∀ t ∈ Icc 0 T, ∀ j x, u j (t,x) = v j (t,x)) :
    Equation5 v p σ T := by
  intro t ht
  constructor
  · intro x
    simp only [divergence,Pi.add_apply,dx,dy,← partial_congr (hu 0) (hv 0) (h t ht 0),
      ← partial_congr (hu 1) (hv 1) (h t ht 1)]
    exact (he t ht).1 x
  intro j x
  rw [← (he t ht).2,momentum,momentum,
    imbalance_congr (hu j) (hv j) hT (fun s hs => h s hs j) ht]
  simp only [imbalance,transport,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,h t ht]

/-- The initial curl (almost everywhere) and the initial mean determine
the velocity. The pressure is determined up to a function of time. -/
theorem Equation5.unique_of_curl (he : Equation5 u p σ T) (he' : Equation5 v q σ T)
    (hu : SmoothVelocity u) (hv : SmoothVelocity v) (hp : Smooth p) (hq : Smooth q)
    (hT : 0 < T) (hσ : 0 ≤ σ) (hm : initialMean u = initialMean v)
    (h0 : ∀ᵐ x ∂torusVolume 2, curl u (0,x) = curl v (0,x)) :
    (∀ t ∈ Icc 0 T, ∀ j x, u j (t,x) = v j (t,x)) ∧
    ∀ t ∈ Icc 0 T, ∀ x, p (t,x) - q (t,x) = mean p t - mean q t := by
  have h₁ := he.centered hu hp
  have h₂ := he'.centered hv hq
  rw [← hm] at h₂
  let a := initialMean u
  have hi : ∀ᵐ x ∂torusVolume 2, curl (relativeVelocity a u) (0,x) =
      curl (relativeVelocity a v) (0,x) := by
    simpa only [hu.curl_relative,hv.curl_relative,inFrame_apply,zero_smul,add_zero] using h0
  have hc := h₁.1.unique_centered h₂.1 (hu.relative a) (hv.relative a) (hp.in_frame a)
    (hq.in_frame a) hT hσ h₁.2 h₂.2 hi
  have heq (t) (ht : t ∈ Icc 0 T) (j) (x) : u j (t,x) = v j (t,x) := by
    rw [← restore_velocity a u,← restore_velocity a v,hc t ht j]
  exact ⟨heq,fun _ ht x => pressure_unique hp hq (he.change_velocity hu hv hT heq) he' ht x⟩

theorem Equation5.unique (he : Equation5 u p σ T) (he' : Equation5 v q σ T)
    (hu : SmoothVelocity u) (hv : SmoothVelocity v) (hp : Smooth p) (hq : Smooth q)
    (hT : 0 < T) (hσ : 0 ≤ σ) (h0 : ∀ j x, u j (0,x) = v j (0,x)) :
    (∀ t ∈ Icc 0 T, ∀ j x, u j (t,x) = v j (t,x)) ∧
    ∀ t ∈ Icc 0 T, ∀ x, p (t,x) - q (t,x) = mean p t - mean q t := by
  refine he.unique_of_curl he' hu hv hp hq hT hσ ?_ ?_
  · funext j
    simp only [initialMean,mean,h0]
  exact ae_of_all _ fun x => congrArg₂ (· - ·)
    (partial_congr (hu 1) (hv 1) (h0 1) 0 x) (partial_congr (hu 0) (hv 0) (h0 0) 1 x)

end

end Fluid

end JabinWang
