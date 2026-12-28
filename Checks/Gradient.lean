import JabinWang.Theorem1Classical
import Checks.VortexCurvature

/-!
# An attained gradient bound for a reference with no classical second derivative
-/

namespace JabinWang

open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace Checks.Gradient

open VortexWave Real Vortex VortexHeat Inviscid FirstOrder

theorem no_second_order : ¬ ContDiff ℝ 2 profile := by
  intro h
  have hf : ContDiff ℝ 2 (fun x => log (profile x)) := h.log fun x => (positive x).ne'
  have hh : ContDiff ℝ 1 (cellPartial 1 (fun x => log (profile x))) :=
    (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
  exact log_corner (hh.differentiable le_rfl 0)

/-- There is no smoother choice of the continuous representative on the
closed slab. Nevertheless its ordinary gradient realizes the exact
essential bound of the original reference. -/
theorem attained {T : ℝ} (hT : 0 < T) :
    let r := fun _ : ℝ => profile
    ∃ c, 0 < c ∧ TorusReference r T c ∧
      ∃ v, ClassicalReference r v T c ∧ SpaceTimeFluxEquation K 0 v shearBasis 0 T ∧
        (∀ s ∈ Icc 0 T, ¬ ContDiff ℝ 2 (v s)) ∧
        ∃ x ∈ Icc (0 : Cell 2) 1,
          gradientMaximum r T = ENNReal.ofReal (classicalLength profile x) ∧
          ∀ y, classicalLength profile y ≤ classicalLength profile x := by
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
  obtain ⟨v,hv,he'⟩ := reference_classical hT hc e.orthonormal hk hd.div_mem (zero_field e)
    hr.torus_reference he
  have hcont : ContinuousOn (Function.uncurry r) (Icc 0 T ×ˢ univ) :=
    (profile_c1.continuous.comp continuous_snd).continuousOn
  have hv' := hv.eq_of_continuous hT hcont hv.agree
  obtain ⟨t,ht,x,hx,hg,hl⟩ := hv.gradient_attained hT
  refine ⟨_,hc,hr.torus_reference,v,hv,he',fun s hs => ?_,x,hx,?_⟩
  · rw [hv' hs]
    exact no_second_order
  · have hl' := hl t ht
    rw [hv' ht] at hg hl'
    exact ⟨hg,hl'⟩

end Checks.Gradient

end JabinWang
