import JabinWang.FluidTest

/-!
# The weak vorticity equation and the classical system for smooth data
-/

namespace JabinWang
namespace Fluid

open MeasureTheory Set Filter SquareGreen
open scoped ContDiff Topology

noncomputable section

variable {f g : Scalar} {u : Velocity} {σ t : ℝ} {z : Point}

variable {T : ℝ} {φ : Scalar}

def rhs (f : Scalar) (σ : ℝ) : Scalar := σ • laplace f - transport (induced f) f

theorem rhs_smooth (hf : Smooth f) (σ : ℝ) : Smooth (rhs f σ) :=
  (hf.lap.smul σ).sub ((smooth_induced hf).transport_smooth hf)

theorem flux_pairing (hf : Smooth f) (σ : ℝ) {M : ℝ}
    (hs : SpatialSobolev (Function.curry f t) (classicalFields (Function.curry f) t) M)
    {ψ : Cell 2 → ℝ} (hψ : PeriodicTest ψ) :
    cellFluxAction (Function.curry f t) (flow 1 (Function.curry f t)) σ ψ =
      ∫ x, rhs f σ (t,x) * ψ x ∂torusVolume 2 := by
  have hi : Integrable (Function.curry f t) (torusVolume 2) := (hf.slice t).integrable
  have hd : ∀ g, PeriodicTest g → (∫ x, (0 : ℝ) * g x ∂torusVolume 2) =
      -(∑ j, ∫ x, flow 1 (Function.curry f t) j x * cellPartial j g x ∂torusVolume 2) := by
    intro g hg
    exact (by simp : (∫ x, (0 : ℝ) * g x ∂torusVolume 2) = 0).trans
      (flow_divergence 1 hi g hg).symm
  rw [hs.flux_pairing (flow_integrable 1 hi) (integrable_const 0) hd σ hψ]
  have hc (i : Fin 2) : cellPartial i (Function.curry f t) =
      fun x => D (spaceAxis i) f (t,x) := funext (hf.space i t)
  have hv (i : Fin 2) (x : Cell 2) :
      flow 1 (Function.curry f t) i x = induced f i (t,x) := (induced_flow hf t i x).symm
  simp only [classicalFields, Fin.sum_univ_two, Equiv.symm_apply_apply, hc,
    (hf.derivative _).space, hv, mul_zero, add_zero, rhs, transport, laplace,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, dx, dy]

private theorem residual_pair (hf : Smooth f) (hg : Smooth g) (hφ : Smooth φ) (hT : 0 ≤ T) :
    (∫ s in (0 : ℝ)..T, ∫ x, (f - g) (s,x) * φ (s,x) ∂torusVolume 2) =
    (∫ s in (0 : ℝ)..T, ∫ x, f (s,x) * φ (s,x) ∂torusVolume 2) -
    (∫ s in (0 : ℝ)..T, ∫ x, g (s,x) * φ (s,x) ∂torusVolume 2) := by
  have hi {k : Scalar} (h : Smooth k) : IntervalIntegrable
      (fun s => ∫ x, k (s,x) * φ (s,x) ∂torusVolume 2) volume 0 T := by
    rw [intervalIntegrable_iff]
    exact (continuous_cell_time_integrable (h.mul hφ).1.continuous hT).integral_prod_left
  rw [← intervalIntegral.integral_sub (hi hf) (hi hg)]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [Pi.sub_apply, sub_mul]
  exact integral_sub ((hf.mul hφ).slice s).integrable ((hg.mul hφ).slice s).integrable

theorem weak_iff_classical (hf : Smooth f) (hT : 0 < T) :
    Equation4 1 (Function.curry f) σ T ↔ Classical4 f σ T := by
  obtain ⟨A,_,hs⟩ := SmoothReference.spatial_of_slices (r := Function.curry f) T hf.1 hf.slice
  rw [equation4_iff_flux hT.le (hs.mono fun _ h => torusSobolev_iff.mpr ⟨_,h⟩)]
  have hp (φ : Scalar) (hφ : Smooth φ) (ht : CompactTime T φ) :
      timePair (Function.curry f) T φ =
        -(∫ s in (0 : ℝ)..T, cellFluxAction (Function.curry f s) (flow 1 (Function.curry f s))
          σ (fun x => φ (s,x))) ↔
      (∫ s in (0 : ℝ)..T, ∫ x, (dt f - rhs f σ) (s,x) * φ (s,x) ∂torusVolume 2) = 0 := by
    rw [hf.time_pair hT.le hφ ht, neg_inj,
      residual_pair (hf.derivative (1,0)) (rhs_smooth hf σ) hφ hT.le, sub_eq_zero]
    apply iff_of_eq
    congr 1
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hT.le, restrict_Ioc_eq_restrict_Icc]
    exact hs.mono fun q hq => flux_pairing hf _ hq (hφ.slice q)
  have he : dt f - rhs f σ = imbalance (induced f) σ f := by
    unfold rhs imbalance
    abel
  constructor
  · intro h
    have hz := ((hf.derivative (1,0)).sub (rhs_smooth hf σ)).zero_of_test hT
      (fun ψ hψ ht => (hp ψ hψ ht).mp (h ψ hψ.1 hψ.2 ht))
    rw [he] at hz
    exact hz
  intro h ψ hc hper ht
  apply (hp ψ ⟨hc,hper⟩ ht).mpr
  rw [he, intervalIntegral.integral_of_le hT.le]
  refine (integral_congr_ae (g := fun _ => (0 : ℝ)) ?_).trans (integral_zero _ _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
  simp [h q (Ioc_subset_Icc_self hq)]

/-- Equation (4) as used in the particle estimates and the velocity
formulation (5) are equivalent for smooth, mean-zero periodic lifts. -/
theorem vorticity_iff_navier_stokes (hf : Smooth f) (hT : 0 < T)
    (hm : ∀ s ∈ Icc 0 T, mean f s = 0) :
    Equation4 1 (Function.curry f) σ T ↔
      ∃ p, Smooth p ∧ (∀ s, mean p s = 0) ∧ Equation5 (induced f) p σ T :=
  (weak_iff_classical hf hT).trans (equation4_iff_5 hf hT hm)

end

end Fluid

end JabinWang
