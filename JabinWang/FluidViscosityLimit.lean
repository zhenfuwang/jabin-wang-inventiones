import JabinWang.FluidDirichlet
import JabinWang.FluidVelocityGap

/-!
# Uniform H¹ stability and viscosity limits for smooth solutions of (5)
-/

namespace JabinWang
namespace Fluid

open MeasureTheory Set Filter SquareGreen
open scoped ContDiff Topology

noncomputable section

variable {f g : Scalar} {u : Velocity} {σ t : ℝ} {z : Point}


open Inviscid
open scoped ENNReal

variable {p q : Scalar} {v : Velocity} {T τ B : ℝ}

/-- Squared inhomogeneous H¹ distance on the periodic cell. -/
def h1Gap (u v : Velocity) (t : ℝ) := velocityGap u v t + gradientGap u v t

def intervalH1Gap (u v : Velocity) (T : ℝ) :=
  ⨆ t ∈ Icc 0 T, ENNReal.ofReal (h1Gap u v t)

theorem Equation5.h1Gap_le (he : Equation5 u p τ T) (he' : Equation5 v q σ T)
    (hu : SmoothVelocity u) (hv : SmoothVelocity v) (hp : Smooth p) (hq : Smooth q)
    (hm : initialMean u = initialMean v) (ht : t ∈ Icc 0 T) :
    h1Gap u v t ≤ (velocityFactor + 1) * curlGap u v t := by
  rw [h1Gap,hu.gradientGap_eq hv (he t ht).1 (he' t ht).1,add_mul,one_mul]
  exact add_le_add (he.velocityGap_le he' hu hv hp hq hm ht) le_rfl

theorem Equation5.h1_stability (he : Equation5 v q σ T)
    (hv : SmoothVelocity v) (hq : Smooth q) (hT : 0 < T) (hσ : 0 ≤ σ)
    (hB : ∀ x, |curl v (0,x)| ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : Velocity} {p : Scalar} {τ : ℝ},
      SmoothVelocity u → Smooth p → 0 ≤ τ → Equation5 u p τ T →
      initialMean u = initialMean v → (∀ x, |curl u (0,x)| ≤ B) →
      ∀ t ∈ Icc 0 T, h1Gap u v t ≤ C * (curlGap u v 0 + |σ - τ|) ∧
        ((τ = 0 → σ = 0) →
          h1Gap u v t ≤ C * (curlGap u v 0 + mismatch σ τ * t)) := by
  obtain ⟨C,hC,hh⟩ := he.curl_stability hv hq hT hσ hB
  have hk := velocityFactor_nonneg
  refine ⟨(velocityFactor + 1) * C,by positivity,?_⟩
  intro u p τ hu hp hτ hu' hm hb t ht
  have h := hu'.h1Gap_le he hu hv hp hq hm ht
  have h' := hh hu hp hτ hu' hm hb t ht
  rw [mul_assoc]
  refine ⟨h.trans (mul_le_mul_of_nonneg_left h'.1 (by positivity)),fun hz => ?_⟩
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (h'.2 hz) (by positivity))

/-- The limit solution can be Euler or Navier–Stokes. The approximating
solutions need a uniform bound only on their initial curls. -/
theorem Equation5.h1_limit {w : ℕ → Velocity} {π : ℕ → Scalar} {ν : ℕ → ℝ}
    (he : Equation5 v q σ T) (hv : SmoothVelocity v) (hq : Smooth q)
    (hT : 0 < T) (hσ : 0 ≤ σ) (hB : ∀ x, |curl v (0,x)| ≤ B)
    (hw : ∀ n, SmoothVelocity (w n)) (hπ : ∀ n, Smooth (π n)) (hpos : ∀ n, 0 ≤ ν n)
    (hsol : ∀ n, Equation5 (w n) (π n) (ν n) T)
    (hm : ∀ n, initialMean (w n) = initialMean v)
    (hb : ∀ n x, |curl (w n) (0,x)| ≤ B)
    (hν : Tendsto ν atTop (𝓝 σ)) (h0 : Tendsto (fun n => curlGap (w n) v 0) atTop (𝓝 0)) :
    Tendsto (fun n => intervalH1Gap (w n) v T) atTop (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := he.h1_stability hv hq hT hσ hB
  have hlim := ENNReal.tendsto_ofReal ((h0.add (hν.const_sub σ).abs).const_mul C)
  simp only [sub_self,abs_zero,add_zero,mul_zero,ENNReal.ofReal_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le _) (Eventually.of_forall fun n => ?_)
  exact iSup₂_le fun t ht => ENNReal.ofReal_le_ofReal
    (hc (hw n) (hπ n) (hpos n) (hsol n) (hm n) (hb n) t ht).1

/-- With a fixed initial velocity the only error is the viscosity mismatch.
There is no lower bound on the approximating positive viscosity. -/
theorem Equation5.same_initial_rate (he : Equation5 v q σ T)
    (hv : SmoothVelocity v) (hq : Smooth q) (hT : 0 < T) (hσ : 0 ≤ σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : Velocity} {p : Scalar} {τ : ℝ},
      SmoothVelocity u → Smooth p → 0 ≤ τ → Equation5 u p τ T →
      (∀ j x, u j (0,x) = v j (0,x)) → ∀ t ∈ Icc 0 T,
      h1Gap u v t ≤ C * |σ - τ| ∧
        ((τ = 0 → σ = 0) → h1Gap u v t ≤ C * (mismatch σ τ * t)) := by
  obtain ⟨B,hB⟩ := (hv.smooth_curl.slice 0).bounded
  obtain ⟨C,hC,h⟩ := he.h1_stability hv hq hT hσ (B := B) hB
  refine ⟨C,hC,?_⟩
  intro u p τ hu hp hτ he' h0 t ht
  have hm : initialMean u = initialMean v := by funext j; simp only [initialMean,mean,h0]
  have hi (x) : curl u (0,x) = curl v (0,x) := congrArg₂ (· - ·)
    (partial_congr (hu 1) (hv 1) (h0 1) 0 x) (partial_congr (hu 0) (hv 0) (h0 0) 1 x)
  have hb (x) : |curl u (0,x)| ≤ B := (congrArg abs (hi x)).trans_le (hB x)
  have hz : curlGap u v 0 = 0 := by simp [curlGap,squareGap,hi]
  simpa only [hz,zero_add] using h hu hp hτ he' hm hb t ht

/-- Uniform convergence to a smooth Euler flow in the squared H¹ norm at
rate C τ t. This conclusion concerns the PDEs after the particle limit. -/
theorem Equation5.euler_rate (he : Equation5 v q 0 T)
    (hv : SmoothVelocity v) (hq : Smooth q) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : Velocity} {p : Scalar} {τ : ℝ},
      SmoothVelocity u → Smooth p → 0 ≤ τ → Equation5 u p τ T →
      (∀ j x, u j (0,x) = v j (0,x)) → ∀ t ∈ Icc 0 T, h1Gap u v t ≤ C * τ * t := by
  obtain ⟨C,hC,h⟩ := he.same_initial_rate hv hq hT le_rfl
  refine ⟨C/4,by positivity,?_⟩
  intro u p τ hu hp hτ he' h0 t ht
  have hl := (h hu hp hτ he' h0 t ht).2 (fun _ => rfl)
  rw [mismatch_zero] at hl
  exact hl.trans_eq (by ring)

end

end Fluid

end JabinWang
