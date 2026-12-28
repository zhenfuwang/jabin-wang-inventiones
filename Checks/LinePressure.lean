import Checks.LineCompression

/-!
# Exact interaction with a correlated particle law
-/

namespace JabinWang
open MeasureTheory Filter Set Real FirstOrder
open scoped ENNReal Topology RealInnerProductSpace

namespace Checks.Compression
noncomputable section


open Jump Waves

theorem pressure_moment :
    (∫ y, compression y * weight y ∂torusVolume 2) = -1/2 := by
  let v := cosine (1 : Fin 2)
  have ht := cosine_test (1 : Fin 2)
  have hh : PeriodicTest (fun x => v x ^ 2) :=
    ⟨ht.1.pow 2,fun b x => congrArg (fun t : ℝ => t ^ 2) (ht.2 b x)⟩
  have he (x) : compression x * weight x = k * v x - v x ^ 2 := by
    change k * v x * (1 - v x / k) = _
    have h := k_pos
    field_simp
  have hv : (∫ x, v x ^ 2 ∂torusVolume 2) = 1 / 2 := cosine_second_moment 1
  simp_rw [he]
  rw [integral_sub (ht.integrable.const_mul _) hh.integrable,integral_const_mul,hv]
  norm_num [cosine_mean]

theorem empirical (i : Fin 2) :
    particleAction μ (kernelDiv force) () i (fun _ => 1) = -1/4 := by
  have ha : RelativeAC μ := fun j l hjl => relative_ae_particleSlice particles 0 j l hjl
  have hb (x) : |compression x| ≤ k := by
    rw [compression,abs_mul,abs_of_pos k_pos]
    exact mul_le_of_le_one_right k_pos.le (cosine_bound 1 x)
  haveI : IsProbabilityMeasure μ := probability.probability
  rw [particleAction_of_function density.action density.measurable density.periodic hb ha i
    (integrable_const _),pair i test,pressure_moment]
  norm_num

theorem mean (x : Cell 2) :
    kernelConvolution (kernelDiv force) () (fun _ => 1) x = 0 := by
  obtain ⟨f,hf⟩ := density.divergence_diagonal bound
  have ht : PeriodicTest (fun _ : Cell 2 => 1) := ⟨contDiff_const,fun _ _ => rfl⟩
  rw [hf.convolution uniform]
  simpa only [compression,integral_const_mul,cosine_mean,mul_one,mul_zero] using
    ((hf.density ()).action _ ht).symm.trans (density.action _ ht)

/-- The factor 1/4 uses both ordered pairs and includes the two averages. -/
theorem signed :
    signedInteraction μ force (fun _ => 1) 0 = 1/4 := by
  have hz (i j : Fin 2) : particleAction μ force j i (fun _ => 0) = 0 := by
    unfold particleAction
    simp only [pairRow,zero_mul,integral_zero,Finset.sum_const_zero,zero_div]
    exact Tendsto.limUnder_eq tendsto_const_nhds
  simp only [signedInteraction,velocityDifference,divergenceDifference,RelativeFlow.score,
    Pi.zero_apply,zero_div,hz,zero_mul,integral_zero,sub_zero,mean,empirical,
    Fin.sum_univ_two,Nat.cast_ofNat]
  norm_num

end
end Checks.Compression
end JabinWang
