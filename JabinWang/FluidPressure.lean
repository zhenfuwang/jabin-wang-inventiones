import JabinWang.FluidMean

/-!
# Reconstruction and uniqueness of the periodic pressure in (5)
-/

namespace JabinWang
namespace Fluid

open MeasureTheory Set Filter SquareGreen
open scoped ContDiff Topology

noncomputable section

variable {f g : Scalar} {u : Velocity} {σ t : ℝ} {z : Point}

variable {p q : Scalar} {T : ℝ}

/-- The sign convention is ∂ₜu + (u · ∇)u = ∇p + σ Δu. -/
def Equation5 (u : Velocity) (p : Scalar) (σ T : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, (∀ x, divergence u (t,x) = 0) ∧
    ∀ j x, momentum u σ j (t,x) = D (spaceAxis j) p (t,x)

/-- The construction also fixes the arbitrary additive function of time. -/
def pressure (u : Velocity) (σ : ℝ) := potential (momentum u σ)

theorem pressure_smooth (hu : SmoothVelocity u) (σ : ℝ) : Smooth (pressure u σ) :=
  (hu.momentum_smooth σ).potential_smooth

theorem pressure_mean (hu : SmoothVelocity u) (σ t : ℝ) : mean (pressure u σ) t = 0 :=
  (hu.momentum_smooth σ).potential_mean t

/-- Spatial derivatives depend only on the chosen time slice. -/
theorem partial_congr (hf : Smooth f) (hg : Smooth g) (he : ∀ x, f (t,x) = g (t,x))
    (j : Fin 2) (x : Cell 2) : D (spaceAxis j) f (t,x) = D (spaceAxis j) g (t,x) := by
  rw [← hf.space, ← hg.space, funext he]

theorem time_congr (hf : Smooth f) (hg : Smooth g) (hT : 0 < T)
    (he : ∀ s ∈ Icc 0 T, ∀ x, f (s,x) = g (s,x)) (ht : t ∈ Icc 0 T) (x : Cell 2) :
    dt f (t,x) = dt g (t,x) := by
  have hd : HasDerivWithinAt (fun s => f (s,x)) (dt g (t,x)) (Icc 0 T) t :=
    (hg.time t x).hasDerivWithinAt.congr (fun s hs => he s hs x) (he t ht x)
  have hu := uniqueDiffOn_Icc hT t ht
  exact ((hf.time t x).hasDerivWithinAt.derivWithin hu).symm.trans (hd.derivWithin hu)

theorem imbalance_congr (hf : Smooth f) (hg : Smooth g) (hT : 0 < T)
    (he : ∀ s ∈ Icc 0 T, ∀ x, f (s,x) = g (s,x)) (ht : t ∈ Icc 0 T)
    (u : Velocity) (σ : ℝ) (x : Cell 2) :
    imbalance u σ f (t,x) = imbalance u σ g (t,x) := by
  have h (j) := partial_congr hf hg (he t ht) j
  have hh (j) := partial_congr (hf.derivative _) (hg.derivative _) (h j) j
  simp only [imbalance, transport, laplace, Pi.sub_apply, Pi.add_apply, Pi.mul_apply,
    Pi.smul_apply, time_congr hf hg hT he ht, dx, dy, hh, h]

theorem Equation5.vorticity (he : Equation5 u p σ T) (hu : SmoothVelocity u) (hp : Smooth p)
    (ht : t ∈ Icc 0 T) (x : Cell 2) : imbalance u σ (curl u) (t,x) = 0 := by
  have ha (j : Fin 2) := partial_congr (hu.momentum_smooth σ j) (hp.derivative _)
    ((he t ht).2 j)
  have hz : curl (momentum u σ) (t,x) = 0 := by
    rw [curl, Pi.sub_apply, dx, dy, ha 1, ha 0, hp.commute, sub_self]
  rw [hu.curl_momentum, Pi.add_apply, Pi.mul_apply, (he t ht).1, zero_mul, add_zero] at hz
  exact hz

theorem pressure_solves (hu : SmoothVelocity u) (hd : divergence u = 0)
    (hm : ∀ j s, mean (u j) s = 0)
    (hv : ∀ t ∈ Icc 0 T, ∀ x, imbalance u σ (curl u) (t,x) = 0) :
    Equation5 u (pressure u σ) σ T := by
  intro t ht
  have hc : ∀ x, curl (momentum u σ) (t,x) = 0 := by
    intro x
    rw [hu.curl_momentum, hd, zero_mul, add_zero, hv t ht]
  exact ⟨fun x => congrFun hd (t,x), (hu.momentum_smooth σ).primitive hc
    (fun j => hu.mean_momentum hd hm σ j t)⟩

/-- Two pressures for the same velocity agree up to their spatial means. -/
theorem pressure_unique (hp : Smooth p) (hq : Smooth q) (he : Equation5 u p σ T)
    (he' : Equation5 u q σ T) (ht : t ∈ Icc 0 T) (x : Cell 2) :
    p (t,x) - q (t,x) = mean p t - mean q t := by
  have hz (j : Fin 2) (y : Cell 2) : D (spaceAxis j) (p - q) (t,y) = 0 := by
    rw [hp.D_sub hq, Pi.sub_apply, ← (he t ht).2, ← (he' t ht).2, sub_self]
  have h := induced_dy_dx (hp.sub hq) t x
  rw [dx, dy, induced_zero_slice (hz 0), induced_zero_slice (hz 1), sub_self,
    Pi.sub_apply, hp.mean_sub hq] at h
  exact sub_eq_zero.mp h.symm

end

end Fluid

end JabinWang
