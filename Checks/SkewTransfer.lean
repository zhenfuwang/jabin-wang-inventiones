import Checks.SkewGauge
import JabinWang.SkewShear

/-!
# The two interfaces with the centered shear in either velocity term
-/

namespace JabinWang

namespace Checks.SkewStrip

open MeasureTheory Filter Set Inviscid Skew StripCollision
open scoped ENNReal RealInnerProductSpace

noncomputable section

open Existence InitialShear

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

def meanField (_ : Cell 2) : E₂ := circleMean singularProfile • shearBasis 0

private theorem constant_divergence {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e : Fin d → E) (v : E) :
    BoundedDivergence (fun _ => v) 0 e := by
  refine ⟨stronglyMeasurable_const,fun _ _ => rfl,measurable_const,fun _ _ => rfl,MemLp.zero,?_⟩
  intro ψ hψ
  have hi (j : Fin d) (_ : j ∈ Finset.univ) :
      Integrable (fun x => ⟪v,e j⟫ * cellPartial j ψ x) (torusVolume d) :=
    (hψ.partial j).integrable.const_mul _
  refine ⟨integrable_finset_sum _ hi,?_⟩
  rw [integral_finset_sum _ hi]
  simp only [Pi.zero_apply,zero_mul,integral_zero,integral_const_mul,hψ.integral_partial,
    mul_zero,Finset.sum_const_zero,neg_zero]

theorem mean_divergence : BoundedDivergence meanField 0 shearBasis :=
  constant_divergence shearBasis (circleMean singularProfile • shearBasis 0)

theorem mean_plus_centered :
    meanField + centeredShear singularProfile shearBasis 0 1 = shearField singularProfile := by
  funext x
  simp only [Pi.add_apply,meanField,centeredShear,circleCentered,shearField,
    ← add_smul,add_sub_cancel]

/-- The ordinary shear has no second moment even under uniform measure.
It can be replaced by its constant mean and a bounded skew potential
without affecting the constructed paths. -/
theorem recoding {N : ℕ} {σ τ T : ℝ} (hN : 0 < N) (hT : 0 < T)
    (hσ : 0 < σ) (hle : σ ≤ τ) :
    ∃ A : Potential 2, ∃ q w,
      A.size ≤ (∫ z in Ico (0 : ℝ) 1, ‖singularProfile z‖) ∧
      Constructed (strip.add A) (initial N 1) q w shearBasis meanField 0 lineKernel τ T ∧
      Constructed strip (initial N 1) q w shearBasis (shearField singularProfile)
        0 lineKernel τ T ∧
      Skew.ReferenceEquation (strip.add A) lineKernel meanField (Lacunary.density σ) shearBasis σ T ∧
      (∀ i, Current q T i) ∧
      QuadraticEstimate q q (Lacunary.density σ) (Lacunary.density σ)
        lineKernel T σ τ (1/2) := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have ht := hσ.trans_le hle
  have hi := finite hN (1 : Fin 2)
  obtain ⟨A,hb,hA⟩ := centeredShear_represents e.orthonormal (by decide : (0 : Fin 2) ≠ 1)
    singularProfile_measurable singularProfile_periodic singularProfile_integrable
  have hm : MemLp meanField ∞ (torusVolume 2) := memLp_top_const _
  obtain ⟨q,w,hq⟩ := exists_constructed (strip.add A) hN hT ht e
    lineKernel_mem lineKernel_solenoidal.div_mem mean_divergence (FieldMultiplier.of_top e hm)
    hi.1.nonneg hi.1.mass (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hi.2)
  have ha := centeredShear_absolute e.orthonormal 0 1 singularProfile_integrable
  have hg := hq.regroup hN hT ht e lineKernel_mem lineKernel_solenoidal.div_mem
    mean_divergence (hA.add strip) ha
  have hr := Lacunary.reference hσ.le T
  have he : meanField + centeredShear singularProfile e 0 1 = shearField singularProfile :=
    mean_plus_centered
  have hv := ((hA.add strip).reference_iff (σ := σ) hr hT.le e.orthonormal lineKernel_mem
    mean_divergence).mpr (by rw [he]; exact reference hσ.le hT.le)
  rw [he] at hg
  obtain ⟨v,hc,_⟩ := hq.compare hN hT hσ hle e lineKernel_mem lineKernel_solenoidal.div_mem
    mean_divergence (by norm_num : (0:ℝ) < 1/2) hr hv
  exact ⟨A,q,w,hb,hq,hg,hv,
    fun i => Current.of_law hT hg.selected.version hg.limit hg.initial_law i (hg.current i).norm,
    (hc.continuous hT ht (Lacunary.continuous hσ.le).continuousOn
      (hq.limit.jointTraceContinuous hT)).1⟩

end

end Checks.SkewStrip

end JabinWang
