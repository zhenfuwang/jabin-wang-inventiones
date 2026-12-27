import JabinWang.FluidUniqueness
import JabinWang.FluidMaximum
import JabinWang.EntropyQuadratic

/-!
# Common vorticity bounds and entropy conversion in translating frames
-/

namespace JabinWang
namespace Fluid

open MeasureTheory Set Filter SquareGreen
open scoped ContDiff Topology

noncomputable section

variable {f g : Scalar} {u : Velocity} {σ t : ℝ} {z : Point}


open scoped ENNReal
variable {p : Scalar} {v : Velocity} {T a B : ℝ}

def framedDensity (u : Velocity) (a : ℝ) :=
  normalized (relativeVelocity (initialMean u) u) a

/-- Squared L² distance of the unscaled, signed vorticities. -/
def curlGap (u v : Velocity) (t : ℝ) : ℝ :=
  squareGap (torusVolume 2) (fun x => curl u (t,x)) (fun x => curl v (t,x))

theorem curlGap_nonneg (u v : Velocity) (t : ℝ) : 0 ≤ curlGap u v t := squareGap_nonneg _ _ _

theorem SmoothVelocity.framed_apply (hu : SmoothVelocity u) (a t : ℝ) (x : Cell 2) :
    framedDensity u a t x = a * curl u (t,x + t • initialMean u) + 1 := by
  simp only [framedDensity,normalized,affine,Function.curry,hu.curl_relative,inFrame_apply]

theorem SmoothVelocity.framed_gap (hu : SmoothVelocity u) (hv : SmoothVelocity v)
    (hm : initialMean u = initialMean v) (a t : ℝ) :
    squareGap (torusVolume 2) (framedDensity u a t) (framedDensity v a t) =
      a ^ 2 * curlGap u v t := by
  let g := fun x => (curl u (t,x) - curl v (t,x)) ^ 2
  have hg (b : Fin 2 → ℤ) : Function.Periodic g (fun j => (b j : ℝ)) := by
    intro x
    exact congrArg (· ^ 2) (congrArg₂ (· - ·)
      ((hu.smooth_curl.slice t).2 b x) ((hv.smooth_curl.slice t).2 b x))
  have he (x) : (framedDensity u a t x - framedDensity v a t x) ^ 2 =
      a ^ 2 * g (x + t • initialMean v) := by
    rw [hu.framed_apply,hv.framed_apply,hm]
    unfold g
    ring
  unfold squareGap
  simp_rw [he]
  rw [integral_const_mul,integral_cell_shift hg]
  rfl

/-- A single scale based on the initial curl works for every nonnegative
diffusivity. The mean of the velocity can be nonzero. -/
theorem Equation5.framed (he : Equation5 u p σ T) (hu : SmoothVelocity u) (hp : Smooth p)
    (hT : 0 < T) (hσ : 0 ≤ σ) (hb : ∀ x, |curl u (0,x)| ≤ B)
    (ha : 0 < a) (hab : a * B ≤ 1 / 2) :
    SmoothReference (framedDensity u a) T (1/2) ∧
    (∀ t ∈ Icc 0 T, ∀ x, framedDensity u a t x ∈ Icc (1/2) (3/2)) ∧
    Equation4 (1/a) (framedDensity u a) σ T := by
  have hh (t) (ht : t ∈ Icc 0 T) (x) : framedDensity u a t x ∈ Icc (1/2) (3/2) := by
    rw [hu.framed_apply]
    have hy := mul_le_mul_of_nonneg_left
      (he.curl_bound hu hp hσ hb ht (x + t • initialMean u)) ha.le
    rw [← abs_of_pos ha,← abs_mul] at hy
    rw [abs_of_pos ha] at hy
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hy.trans hab)
    constructor <;> linarith
  obtain ⟨hc,hm⟩ := he.centered hu hp
  exact ⟨normalized_reference (hu.relative _) (fun t ht x => (hh t ht x).1),hh,
    hc.normalized_equation (hu.relative _) (hp.in_frame _) hT hm ha⟩

theorem framed_transfer (hu : SmoothVelocity u) (hv : SmoothVelocity v)
    (hm : initialMean u = initialMean v) (ha : 0 < a)
    (hu' : ∀ s ∈ Icc 0 T, ∀ x, framedDensity u a s x ∈ Icc (1/2) (3/2))
    (hv' : ∀ s ∈ Icc 0 T, ∀ x, framedDensity v a s x ∈ Icc (1/2) (3/2))
    (ht : t ∈ Icc 0 T) {R b : ℝ} (hb : 0 ≤ b)
    (he : densityKL (torusVolume 2) (framedDensity u a t) (framedDensity v a t) ≤
      ENNReal.ofReal (Real.exp R) *
        (densityKL (torusVolume 2) (framedDensity u a 0) (framedDensity v a 0) + ENNReal.ofReal b)) :
    curlGap u v t ≤ 3 * Real.exp R * (curlGap u v 0 + b / a ^ 2) := by
  have h0 := left_mem_Icc.mpr (ht.1.trans ht.2)
  have hl {w : Velocity} (hw : SmoothVelocity w) {s : ℝ}
      (hs : ∀ x, framedDensity w a s x ∈ Icc (1/2) (3/2)) :
      LogDensity (torusVolume 2) (framedDensity w a s) :=
    LogDensity.of_bounds (by norm_num)
      ((normalized_smooth (hw.relative _) a).slice s).1.continuous.measurable
      (normalized_mass (hw.relative _) _ _) hs
  have h := squareGap_transfer (hl hu (hu' t ht)) (hl hv (hv' t ht))
    (hl hu (hu' 0 h0)) (hl hv (hv' 0 h0)) (by norm_num)
    (hu' t ht) (hv' t ht) (hu' 0 h0) (hv' 0 h0) hb he
  rw [hu.framed_gap hv hm,hu.framed_gap hv hm] at h
  norm_num at h
  field_simp
  linarith

end

end Fluid

end JabinWang
