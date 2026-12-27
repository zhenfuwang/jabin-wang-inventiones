import JabinWang.FluidPressure

/-!
# Equivalence of the classical vorticity and velocity equations on a closed interval
-/

namespace JabinWang
namespace Fluid

open MeasureTheory Set Filter SquareGreen
open scoped ContDiff Topology

noncomputable section

variable {f g : Scalar} {u : Velocity} {σ t : ℝ} {z : Point}

variable {T : ℝ} {p : Scalar}

/-- The scalar equation for smooth vorticity, with unit circulation. -/
def Classical4 (f : Scalar) (σ T : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ x, imbalance (induced f) σ f (t,x) = 0

theorem Classical4.to_velocity (hf : Smooth f) (hT : 0 < T) (hm : ∀ s ∈ Icc 0 T, mean f s = 0)
    (he : Classical4 f σ T) : Equation5 (induced f) (pressure (induced f) σ) σ T := by
  have hu := smooth_induced hf
  have hc (s : ℝ) (hs : s ∈ Icc 0 T) (x : Cell 2) :
      curl (induced f) (s,x) = f (s,x) := by rw [induced_curl hf, hm s hs, sub_zero]
  exact pressure_solves hu (induced_div hf) (induced_mean hf) (fun s hs x =>
    (imbalance_congr hu.smooth_curl hf hT hc hs _ _ x).trans (he s hs x))

/-- Curl eliminates the pressure. A spatially constant velocity is fixed
by imposing zero mean, which identifies the advecting field uniquely. -/
theorem Equation5.to_vorticity (hu : SmoothVelocity u) (hp : Smooth p)
    (hm : ∀ t ∈ Icc 0 T, ∀ j, mean (u j) t = 0) (he : Equation5 u p σ T) :
    Classical4 (curl u) σ T := by
  intro t ht x
  have hv (i : Fin 2) := hu.recover (he t ht).1 (hm t ht) i x
  have h := he.vorticity hu hp ht x
  simpa only [imbalance, transport, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, hv] using h

theorem equation4_iff_5 (hf : Smooth f) (hT : 0 < T) (hm : ∀ t ∈ Icc 0 T, mean f t = 0) :
    Classical4 f σ T ↔
      ∃ p, Smooth p ∧ (∀ t, mean p t = 0) ∧ Equation5 (induced f) p σ T := by
  have hu := smooth_induced hf
  refine ⟨fun h => ⟨_, pressure_smooth hu σ, pressure_mean hu σ,
    h.to_velocity hf hT hm⟩, ?_⟩
  rintro ⟨p,hp,_,he⟩ t ht x
  have hc (s : ℝ) (hs : s ∈ Icc 0 T) (y : Cell 2) :
      curl (induced f) (s,y) = f (s,y) := by rw [induced_curl hf, hm s hs, sub_zero]
  exact (imbalance_congr hu.smooth_curl hf hT hc ht _ _ x).symm.trans (he.vorticity hu hp ht x)

/-- The reconstructed pressure is unique with the chosen normalization. -/
theorem Equation5.pressure_eq (he : Equation5 (induced f) p σ T) (hf : Smooth f)
    (hT : 0 < T) (hm : ∀ t ∈ Icc 0 T, mean f t = 0) (hp : Smooth p) (hz : ∀ t, mean p t = 0)
    (ht : t ∈ Icc 0 T) (x : Cell 2) : p (t,x) = pressure (induced f) σ (t,x) := by
  have hu := smooth_induced hf
  have h := (equation4_iff_5 hf hT hm).mpr ⟨_,hp,hz,he⟩
  have hh := pressure_unique hp (pressure_smooth hu σ) he (h.to_velocity hf hT hm) ht x
  rw [hz, pressure_mean hu, sub_zero] at hh
  exact sub_eq_zero.mp hh

/-- The reverse implication also recovers the original velocity at both endpoints. -/
theorem Equation5.recover (hu : SmoothVelocity u) (hp : Smooth p)
    (hm : ∀ s ∈ Icc 0 T, ∀ j, mean (u j) s = 0) (he : Equation5 u p σ T) :
    Smooth (curl u) ∧ (∀ s, mean (curl u) s = 0) ∧ Classical4 (curl u) σ T ∧
    ∀ s ∈ Icc 0 T, ∀ j x, induced (curl u) j (s,x) = u j (s,x) :=
  ⟨hu.smooth_curl, hu.mean_curl, he.to_vorticity hu hp hm,
    fun _ hs => hu.recover (he _ hs).1 (hm _ hs)⟩

end

end Fluid

end JabinWang
