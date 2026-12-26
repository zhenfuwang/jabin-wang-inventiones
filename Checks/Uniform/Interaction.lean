import Checks.Uniform.Drift
import JabinWang.DivergenceFreeKernel
import JabinWang.TranslatedColumn

/-!
# Uniform stationary law for singular solenoidal interactions

On the uniform law the score vanishes. The potential representation
therefore pairs its matrix only with the test Hessian. Freezing the
other particles reduces this pairing to the translated double divergence
identity in a single cell.
-/

namespace JabinWang.Checks
open MeasureTheory Finset
open scoped RealInnerProductSpace

variable {N d : ℕ} {φ : (Fin N → Cell d) → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {B : ℝ}

private noncomputable def testHessian (φ : (Fin N → Cell d) → ℝ)
    (i : Fin N) (k : Fin (d * d)) : (Fin N → Cell d) → ℝ :=
  jointPartial i (finProdFinEquiv.symm k).2 (jointPartial i (finProdFinEquiv.symm k).1 φ)

private theorem uniform_entry_integrable (hk : KernelSplit κ W 0 B)
    (hφ : JointPeriodicTest φ) (i l : Fin N) (k : Fin (d * d)) :
    Integrable (fun x => translatedMatrix W k (x i) (x l) * testHessian φ i k x)
      (Measure.pi fun _ => torusVolume d) := by
  let a := finProdFinEquiv.symm k
  have hi := joint_integrable (partial_joint (partial_joint hφ i a.1) i a.2)
  have hm : Measurable (fun x : Fin N → Cell d => (x i, x l)) := by fun_prop
  exact hi.bdd_mul ((translatedMatrix_measurable hk.matrix_meas k).comp hm).aestronglyMeasurable
    ⟨B, fun x => by rw [Real.norm_eq_abs]; exact translatedMatrix_bound hk.matrix_bound k _ _⟩

private theorem uniform_pair (hk : KernelSplit κ W 0 B) (hφ : JointPeriodicTest φ) (i l : Fin N) :
    (∑ k, ∫ x, translatedMatrix W k (x i) (x l) * testHessian φ i k x
      ∂Measure.pi fun _ => torusVolume d) = 0 := by
  by_cases hil : l = i
  · subst l
    simp [translatedMatrix, hk.matrix_zero]
  have hi := fun k (_ : k ∈ univ) => uniform_entry_integrable hk hφ i l k
  rw [← integral_finset_sum univ hi]
  refine integral_zero_of_update i (integrable_finset_sum univ hi) (fun x => ?_)
  have he := translated_double_divergence hk.matrix_meas hk.matrix_per hk.matrix_bound
    hk.double (x l) _ (joint_update hφ x i)
  have hd (k : Fin (d * d)) (y) :
      cellHessian (fun z => φ (Function.update x i z)) k y =
        testHessian φ i k (Function.update x i y) := by
    let a := finProdFinEquiv.symm k
    unfold cellHessian
    rw [funext (joint_update_partial hφ x i a.1)]
    exact joint_update_partial (partial_joint hφ i a.1) x i a.2 y
  simpa only [hd, Function.update_self, Function.update_of_ne hil] using he

private theorem uniform_matrix (hk : KernelSplit κ W 0 B) (hφ : JointPeriodicTest φ) (i : Fin N)
    (s : ℝ) :
    (∑ k, ∫ z, testHessian φ i k z.2 *
      particleRow (W (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) i z
        ∂particleSlice (fun _ _ => 1) s) = 0 := by
  have he (k : Fin (d * d)) :
      (∫ z, testHessian φ i k z.2 *
        particleRow (W (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) i z
          ∂particleSlice (fun _ _ => 1) s) =
      (∑ l, ∫ x, translatedMatrix W k (x i) (x l) * testHessian φ i k x
          ∂Measure.pi fun _ => torusVolume d) / N := by
    rw [integral_particleSlice measurable_const (fun _ => zero_le_one),
      ← integral_finset_sum _ (fun l _ => uniform_entry_integrable hk hφ i l k), ← integral_div]
    simp only [one_mul, particleRow, empiricalRowMean, translatedMatrix, ← mul_div_assoc,
      Finset.mul_sum, mul_comm]
  simp_rw [he]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp [uniform_pair hk hφ]


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {e : Fin d → E}

/-- No regularity of the solenoidal kernel beyond Definition 1 is needed. -/
theorem uniform_singular_drift (hd : DivergenceFreeKernel κ) (hk : NegSobolev κ)
    (he : Orthonormal ℝ e) (hF : BoundedDivergence F 0 e) (hi : Integrable F (torusVolume d))
    (hφ : JointPeriodicTest φ) (s : ℝ) :
    kernelConfiguration (N := N) (fun _ _ => 1) e F κ φ s = 0 := by
  let p := fun (_ : ℝ) (_ : Fin N → Cell d) => (1 : ℝ)
  let μ := particleSlice p s
  haveI : IsFiniteMeasure μ := particleSlice_finite (fun _ => zero_le_one) (by simp [p])
  have ha : RelativeAC μ := fun i l hil => relative_ae_particleSlice p s i l hil
  have hj : JointScore μ 0 e := by
    intro i j ψ hψ
    simp only [μ, integral_particleSlice (ρ := p) measurable_const (fun _ => zero_le_one),
      Pi.zero_apply, inner_zero_left, zero_mul, integral_zero, neg_zero, p, one_mul]
    exact integral_jointPartial hψ i j
  have ht := hj.relativeTests (fun _ => MemLp.zero) he (particleSlice_time p s)
    (T := configurationTest e φ) (.inl ⟨φ, hφ, rfl⟩)
  obtain ⟨_, hb⟩ := hk
  obtain ⟨W, hs⟩ := hd.split hb
  change kernelParticleDrift μ F κ e (configurationTest e φ) = 0
  rw [hs.drift_eq ha ht.1 ht.2.1 ht.2.2]
  refine sum_eq_zero fun i _ => ?_
  have hext : (∫ z, ⟪F (z.2 i), (configurationTest e φ).grad i z⟫ ∂μ) = 0 := by
    unfold μ
    rw [integral_particleSlice (ρ := p) measurable_const (fun _ => zero_le_one)]
    simpa only [p, one_mul, configurationTest, inner_sum, real_inner_smul_right, jointPartial,
      mul_comm] using uniform_external hF hi hφ i
  have hz (z : ℝ × (Fin N → Cell d)) :
      particleRow 0 i z = 0 := by simp [particleRow, empiricalRowMean]
  simp only [hext, weightedTestDerivative, configuration_hessian he hφ, hz, Pi.zero_apply,
    inner_zero_left, zero_mul, zero_add, mul_zero, integral_zero, Finset.sum_const_zero, zero_sub,
    neg_eq_zero]
  exact uniform_matrix hs hφ i s

end JabinWang.Checks
