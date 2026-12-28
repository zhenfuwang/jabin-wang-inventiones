import Checks.VortexScoreMoments
import JabinWang.TorusReferenceMomentsIff
import JabinWang.Theorem1Original
import JabinWang.Theorem1SplitKL
import JabinWang.TensorKL

/-!
# Two proofs of Theorem 1 for the nonsmooth stationary vortex
-/

namespace JabinWang

open MeasureTheory Real Set FirstOrder Inviscid Vortex
open scoped ENNReal

namespace Checks.VortexWave
open VortexHeat

theorem profile_entropy_pos {N : ℕ} (hN : 0 < N) :
    0 < particleKL (torusVolume 2) (fun _ : Fin N → Cell 2 => 1) profile := by
  have h : (fun _ : Fin N → Cell 2 => (1:ℝ)) = productDensity N (fun _ => 1) := by
    funext x
    simp [productDensity]
  rw [h,particleKL_tensor hN (ae_of_all _ fun _ => zero_le_one)
    (ae_of_all _ positive) (by simp) mass]
  apply pos_iff_ne_zero.mpr
  intro he
  have ht := (densityKL_eq_zero_iff (ae_of_all _ fun _ => zero_le_one)
    (ae_of_all _ fun x => (positive x).le) (by simp) mass).mp he
  have hu : profile = fun _ => 1 := Measure.eq_of_ae_eq
    (periodic_ae_eq periodic (fun _ _ => rfl) ht.symm) profile_c1.continuous continuous_const
  apply log_corner
  rw [hu,show cellPartial 1 (fun _ : Cell 2 => log 1) = fun _ => 0 by
    funext x
    simp [cellPartial]]
  exact differentiableAt_const _

/-- Both proofs control a strictly positive entropy on the complete
closed interval for the same reference, although its log score has
no classical derivative at zero. The velocity is not square integrable. -/
theorem two_bounds {T : ℝ} (hT : 0 < T) :
    let r := fun _ : ℝ => profile
    (∀ j, ¬ MemLp (cutoffKernel 1 j) 2 (torusVolume 2)) ∧
    (¬ DifferentiableAt ℝ (cellPartial 1 (fun x => log (profile x))) 0) ∧
    curvatureRate r T ≠ ∞ ∧ ∃ c, 0 < c ∧ TorusReference r T c ∧
      ∀ N : ℕ, 0 < N → ∀ τ, 0 < τ →
        let p := fun (_ : ℝ) (_ : Fin N → Cell 2) => (1:ℝ)
        ∀ t ∈ Icc 0 T, 0 < particleKL (torusVolume 2) (p t) (r t) ∧
          particleKL (torusVolume 2) (p t) (r t) + 1/N ≤
            min (splitUpper p r K 0 T 0 τ τ c t)
              (shiftedKLUpper p r K 0 τ (w1ComparisonConstant p r 0 T 0 τ τ c) t) := by
  intro r
  obtain ⟨G,M,hm⟩ := moment_data
  have hr : MomentReference r T G M := hm T
  have hR := cutoff_correction 1
  have hk : NegSobolev K := hR.biot_mem 1
  have hd : DivergenceFreeKernel K := hR.biot_divergence 1
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hc := densityFloor_pos 2 G
  have hw := (hr.torus_reference.data (referenceExponent_mem 2)).1
  have he := (functionFlux_iff_compact (hR.biot_integrable 1).density hT.le hw).mp (equation hT.le)
  refine ⟨fun j => hR.not_memLp one_ne_zero j le_rfl,log_corner,hr.curvature_finite,
    _,hc,hr.torus_reference,?_⟩
  intro N hN τ hτ p t ht
  have hs : EntropySolution p shearBasis 0 0 K τ T :=
    ⟨0,(uniform_solenoidal_closed N hT hτ e hk hd (zero_field e)).toCompactEntropySolution⟩
  have h₁ := theorem1_split_shifted hN hT hτ e hk hd.div_mem (zero_field e)
    hc hw he hs hr.curvature_finite
  have h₂ := theorem1_original_traces hN hT hτ e hk hd.div_mem (zero_field e) hc hw he hs
  have hp : JointTraceContinuous p T := by
    intro φ _
    dsimp only [p]
    exact continuousOn_const
  have hv : ContinuousOn (Function.uncurry r) (Icc 0 T ×ˢ univ) :=
    (profile_c1.continuous.comp continuous_snd).continuousOn
  exact ⟨profile_entropy_pos hN,le_min (h₁.continuous hτ le_rfl hv hp ht)
    (h₂.continuous hτ le_rfl hv hp ht)⟩

end Checks.VortexWave
end JabinWang
