import Checks.JumpPair
import Checks.Drift.ShearField
import JabinWang.SmoothDistribution

/-!
# Exact nonzero value in Lemma 4 for singular divergence
-/

namespace JabinWang
open MeasureTheory Filter Set Real FirstOrder
open scoped ENNReal Topology RealInnerProductSpace

namespace Checks.Jump
noncomputable section

def particles (_ : ℝ) := joint

def μ := particleSlice particles 0

theorem probability : ParticleSection particles (jointLogGradient joint shearBasis) shearBasis 0 :=
  joint_test.particleSection pos mass shearBasis_orthonormal 0

theorem pair (i : Fin 2) {f : Cell 2 → ℝ} (hf : PeriodicTest f) :
    pairRow μ i (fun _ => 1) f = (∫ y, f y * weight y ∂torusVolume 2) / 2 := by
  have he := integral_particleSlice (ρ := particles) (s := 0) probability.measurable
    probability.nonneg
  unfold pairRow μ
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide,Finset.sum_singleton,he]
    simp only [one_mul,particles,direct hf,Nat.cast_ofNat]
  · rw [show Finset.univ.erase (1 : Fin 2) = {0} by decide,Finset.sum_singleton,he]
    simp only [one_mul,particles,reverse hf,Nat.cast_ofNat]

theorem empirical_divergence (i : Fin 2) :
    particleAction μ (kernelDiv kernel) () i (fun _ => 1) = -(1 / (2 * π)) / 2 := by
  have ha := regularizedKernel_approximation lineKernel_mem lineKernel_solenoidal.div_mem
  rw [← action]
  refine Tendsto.limUnder_eq (((ha.convergence.tests 0 weight test).div_const 2).congr'
    (Eventually.of_forall fun n => ?_))
  dsimp only
  rw [regularized_divergence,pair i (ha.smooth n 0)]
  rfl

theorem uniform : TorusW11 (fun _ : Cell 2 => 1) 0 := by
  have ht : PeriodicTest (fun _ : Cell 2 => 1) := ⟨contDiff_const,fun _ _ => rfl⟩
  have he : (fun j => cellPartial j (fun _ : Cell 2 => (1:ℝ))) = 0 := by
    funext j x
    simp [cellPartial]
  rw [← he]
  exact ht.w11

theorem mean_divergence (x : Cell 2) :
    kernelConvolution (kernelDiv kernel) () (fun _ => 1) x = 0 := by
  obtain ⟨J,hj⟩ := bounded.vector_diagonal
  obtain ⟨V,hV⟩ := hj.div_size.diagonal
  simp [hV.convolution uniform]

theorem signed :
    signedInteraction μ kernel (fun _ => 1) 0 = 1 / (4 * π) := by
  have hz (i j : Fin 2) : particleAction μ kernel j i (fun _ => 0) = 0 := by
    unfold particleAction
    simp only [pairRow,zero_mul,integral_zero,Finset.sum_const_zero,zero_div]
    exact Tendsto.limUnder_eq tendsto_const_nhds
  simp only [signedInteraction,velocityDifference,divergenceDifference,RelativeFlow.score,
    Pi.zero_apply,zero_div,hz,zero_mul,integral_zero,sub_zero,mean_divergence,
    empirical_divergence,Fin.sum_univ_two,Nat.cast_ofNat]
  ring

/-- A nonzero check of the sign and of both factors of 1/N. The
divergence has no L¹ density and its negative norm is exactly 1/2. -/
theorem estimate {β : ℝ} (hβ : 0 < β) :
    1 / (4 * π) ≤ β / 4 * sliceFisher particles (jointLogGradient joint shearBasis)
        shearBasis (fun _ => 1) 0 0 +
      16 * Real.exp 1 ^ 2 / β *
        (particleEntropy (torusVolume 2) joint (fun _ => 1) + 1/2) := by
  have hm : GradientSize (d := 2) 0 0 := ⟨le_rfl,by simp⟩
  have h := lemma4_sobolev (by decide) hβ shearBasis_orthonormal probability uniform
    (c := 1) one_pos (by simp) (by simp) hm bounded
  rw [divergence_norm] at h
  refine (le_abs_self _).trans ?_
  rw [← signed]
  refine h.trans_eq ?_
  simp only [lemma4Cost,Nat.cast_ofNat,particles]
  ring

end
end Checks.Jump
end JabinWang
