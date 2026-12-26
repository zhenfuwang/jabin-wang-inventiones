import Checks.SingularTheorem
import Checks.CosineTheorem
import JabinWang.Theorem1Approximation

/-!
# Smooth approximations of line and cosine interactions

One test has no integrable limiting kernel. In the other, the divergence
term is strictly negative and its limit cancels the Fisher information.
-/

namespace JabinWang.Checks
open MeasureTheory Set Filter
open scoped Topology ENNReal

theorem lineKernel_approximation :
    SmoothKernelApproximation (regularizedKernel lineKernel) lineKernel ∧
      ∀ n, kernelNorm (functionKernel (regularizedKernel lineKernel n)) ≤ 1 / 2 :=
  ⟨regularizedKernel_approximation lineKernel_mem lineKernel_solenoidal.div_mem, fun n =>
    (regularizedKernel_norm lineKernel_mem lineKernel_solenoidal.div_mem n).trans_eq
      lineKernel_norm⟩

theorem lineKernel_theorem1_approximation {N : ℕ} {t σ : ℝ} (hN : 0 < N)
    (ht : 0 < t) (hσ : 0 < σ) {L : ℕ → Fin 2 → Cell 2 → ℝ}
    (ha : SmoothKernelApproximation L lineKernel) :
    let F := shearField singularProfile
    let p := fun (_ : ℝ) (_ : Fin N → Cell 2) => (1 : ℝ)
    let r := fun (_ : ℝ) (_ : Cell 2) => (1 : ℝ)
    FluxEquationByApproximation L F r shearBasis σ t ∧
    EntropySolutionByApproximation p 0 shearBasis F 0 L σ t ∧
    (∀ s ∈ Icc 0 t, DissipationByApproximation (E := EuclideanSpace ℝ (Fin 2)) p 0 0 L σ s) ∧
    ApproximationEstimate p r 0 shearBasis F 0 lineKernel L t σ σ 1 ∧
    ∀ s ∈ Icc 0 t, particleKL (torusVolume 2) (p s) (r s) ≤
      FirstOrder.extendedUpper p r lineKernel 0 t σ σ 1 s := by
  intro F p r
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  obtain ⟨_, heq, hsol, _⟩ := lineKernel_theorem1 hN ht hσ
  have hr := uniform_reference 2 t
  have hF := (singularShear_current N).1
  have h0 : absoluteKL (Measure.pi fun _ => torusVolume 2) (p 0) ≠ ∞ := by
    simp [p, absoluteKL, densityKL]
  have hm := (ha.flux_iff ht.le (hr.data (referenceExponent_mem 2)).1
    shearBasis_orthonormal hF).mpr heq
  have hw := hsol.approximation ha ht shearBasis_orthonormal h0
  have hb := theorem1_approximation hN ht hσ le_rfl zero_lt_one e ha hF hr hm hw.1
  exact ⟨hm, hw.1, hw.2, hb, hb.continuous ht continuousOn_const
    (fun _ _ => continuousOn_const)⟩

theorem cosine_production_limit {N d : ℕ} {t : ℝ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (j : Fin d) (hN : 1 < N) (ht : 0 < t) (e : OrthonormalBasis (Fin d) ℝ E)
    {L : ℕ → Fin d → Cell d → ℝ}
    (ha : SmoothKernelApproximation L (functionKernel (gibbsKernel (cosinePotential j)))) :
    let W := cosinePotential j
    let p := fun _ : ℝ => gibbsDensity (N := N) W
    let w := (configurationTest e (p 0)).grad
    let μ := particleLaw (Measure.pi fun _ => torusVolume d) p t
    let I := scoreEnergy μ (densityScore p w)
    0 < I ∧ Tendsto (fun n => functionDivergence μ (classicalDivergence (L n))) atTop
      (𝓝 (-I)) := by
  intro W p w μ I
  have h := cosine_pair j
  obtain ⟨_, hb⟩ := h.balance N
  obtain ⟨hk, hd⟩ := h.membership
  have hw := ((hb.solution e.orthonormal ht.le).weak ht.le).compact ht zero_lt_one e hk hd
    (zero_field e).measurable
  have h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (p 0) ≠ ∞ :=
    (absoluteKL_formula (ae_of_all _ fun x => (hb.positive x).le) hb.mass).1.mpr hb.entropy
  have hp := hw.pairTests_closed e ht zero_lt_one hk hd (zero_field e) h0 (right_mem_Icc.mpr ht.le)
  have hx := cosine_nonzero hN (⟨0, zero_lt_one.trans hN⟩ : Fin N) j
  refine ⟨(h.density N).strict_fisher hx e.orthonormal ht, ?_⟩
  have heq : kernelParticleDivergence μ (functionKernel (gibbsKernel W)) = -I :=
    hb.divergence e.orthonormal ht.le
  rw [← heq]
  exact ha.production hp

end JabinWang.Checks
