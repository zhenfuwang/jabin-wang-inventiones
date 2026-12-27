import JabinWang.FluidEstimator

/-!
# Explicit scaled particle densities for smooth vorticity
-/

namespace JabinWang
namespace Fluid

open MeasureTheory Set Filter SquareGreen
open scoped ContDiff Topology

noncomputable section

variable {f g : Scalar} {u : Velocity} {σ t : ℝ} {z : Point}

variable {T a c : ℝ} {p : Scalar}

/-- A unit background is sufficient because the curl of a periodic
velocity has zero spatial mean. -/
def normalized (u : Velocity) (a : ℝ) := affine a 1 (Function.curry (curl u))

theorem normalized_smooth (hu : SmoothVelocity u) (a : ℝ) :
    Smooth (Function.uncurry (normalized u a)) :=
  (hu.smooth_curl.smul a).add (Smooth.constant 1)

theorem normalized_mass (hu : SmoothVelocity u) (a t : ℝ) :
    (∫ x, normalized u a t x ∂torusVolume 2) = 1 := by
  have hm : (∫ x, curl u (t,x) ∂torusVolume 2) = 0 := hu.mean_curl t
  simp only [normalized, affine, Function.curry]
  rw [integral_add ((hu.smooth_curl.slice t).integrable.const_mul _) (integrable_const _),
    integral_const_mul]
  simp [hm]

theorem normalized_reference (hu : SmoothVelocity u)
    (hl : ∀ s ∈ Icc 0 T, ∀ y, c ≤ normalized u a s y) :
    SmoothReference (normalized u a) T c :=
  ⟨(normalized_smooth hu a).1, fun s => ((normalized_smooth hu a).slice s).2,
    hl, fun s _ => normalized_mass hu a s⟩

theorem SmoothVelocity.choose_scale (hu : SmoothVelocity u) (T : ℝ) :
    ∃ a : ℝ, 0 < a ∧ SmoothReference (normalized u a) T (1/2) ∧
      ∀ s ∈ Icc 0 T, ∀ y, normalized u a s y ≤ 3 / 2 := by
  obtain ⟨B,hB⟩ := hu.smooth_curl.2.boundedOn hu.smooth_curl.1.continuous T
  let a := (2 * (|B| + 1))⁻¹
  have ha : 0 < a := by unfold a; positivity
  have hbound (s : ℝ) (hs : s ∈ Icc 0 T) (y : Cell 2) :
      |a * curl u (s,y)| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos ha]
    unfold a
    rw [inv_mul_le_iff₀ (by positivity)]
    have hl : |curl u (s,y)| ≤ B := hB (s,y) hs
    linarith [le_abs_self B]
  refine ⟨a,ha,normalized_reference hu (fun s hs y => ?_),fun s hs y => ?_⟩
  · change 1 / 2 ≤ a * curl u (s,y) + 1
    linarith [(abs_le.mp (hbound s hs y)).1]
  change a * curl u (s,y) + 1 ≤ 3 / 2
  linarith [(abs_le.mp (hbound s hs y)).2]

theorem normalized_restore (ha : 0 < a) (u : Velocity) (t : ℝ) :
    restore a 1 (normalized u a) t = fun y => curl u (t,y) := by
  ext y
  simp only [restore, normalized, affine, Function.curry, add_sub_cancel_right,
    mul_div_cancel_left₀ _ ha.ne']

theorem Equation5.normalized_equation (he : Equation5 u p σ T)
    (hu : SmoothVelocity u) (hp : Smooth p) (hT : 0 < T)
    (hm : ∀ t ∈ Icc 0 T, ∀ j, mean (u j) t = 0) (ha : 0 < a) :
    Equation4 (1 / a) (normalized u a) σ T := by
  have hd := hu.smooth_curl.signed_data T
  obtain ⟨_,_,hs⟩ := hd.slices
  exact equation4_affine hT.le hd.measurable hd.initial hs a 1
    ((mul_div_cancel₀ 1 ha.ne').symm ▸ he.weak_vorticity hu hp hT hm)

theorem Equation5.normalized_velocity (he : Equation5 u p σ T) (hu : SmoothVelocity u)
    (ha : 0 < a) (ht : t ∈ Icc 0 T) (hm : ∀ j, mean (u j) t = 0) (j : Fin 2) (x : Cell 2) :
    flow (1 / a) (normalized u a t) j x = u j (t,x) := by
  rw [normalized, flow_affine, mul_div_cancel₀ _ ha.ne']
  exact (induced_flow hu.smooth_curl t j x).symm.trans (hu.recover (he t ht).1 hm j x)

end

end Fluid

end JabinWang
