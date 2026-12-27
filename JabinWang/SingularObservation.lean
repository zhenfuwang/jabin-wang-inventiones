import JabinWang.SingularTrace
import JabinWang.SmoothReferenceTime

/-!
# Time-dependent weak tests at first-order regularity
-/

namespace JabinWang
open MeasureTheory Filter Real Finset
open Set (Icc Ioc Ico Ioo)
open scoped ENNReal Topology RealInnerProductSpace ContDiff

namespace SingularFlow
open Inviscid

variable {d : ℕ} {ι : Type*} {A : CellAction d ι} {κ : KernelDistribution d}
  {s t T τ σ c b B C B' C' M L : ℝ}
  {r v : ℝ → Cell d → ℝ} {ψ : Cell d → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ}
  {p q : ℝ × Cell d → ℝ} {P Q : ℝ → Fin d → Cell d → ℝ}

  {φ : ℝ × Cell d → ℝ}
noncomputable def observe (p φ : ℝ × Cell d → ℝ) (t : ℝ) :=
  ∫ x, p (t,x) * φ (t,x) ∂torusVolume d

noncomputable def movingFlux (κ : KernelDistribution d) (F : Cell d → E)
    (e : Fin d → E) (p : ℝ × Cell d → ℝ) (σ : ℝ) (φ : ℝ × Cell d → ℝ) (t : ℝ) :=
  cellFluxAction (Function.curry p t) (torusVelocity κ F (Function.curry p) e t)
    σ (fun x => φ (t,x))

noncomputable def testTime (φ : ℝ × Cell d → ℝ) (z : ℝ × Cell d) :=
  deriv (fun q => φ (q,z.2)) z.1

theorem testTime_continuous (hφ : ContDiff ℝ ∞ φ) : Continuous (testTime φ) :=
  continuous_time_deriv (r := Function.curry φ) hφ

theorem cell_integrable (h : Continuous ψ) : Integrable ψ (torusVolume d) := by
  obtain ⟨R,hr⟩ := (isCompact_Icc : IsCompact (Icc (0 : Cell d) 1)).exists_bound_of_continuousOn
    h.continuousOn
  refine Integrable.of_bound h.aestronglyMeasurable R ?_
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico)] with x hx
  exact hr _ ⟨fun j => (hx j trivial).1, fun j => (hx j trivial).2.le⟩

theorem observe_continuous (hp : Continuous p) (hφ : Continuous φ) (T : ℝ) :
    ContinuousOn (observe p φ) (Icc 0 T) := by
  obtain ⟨R,hr⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc 0 T ×ˢ Icc (0 : Cell d) 1)).exists_bound_of_continuousOn
      (hp.mul hφ).continuousOn
  refine continuousOn_of_dominated (bound := fun _ => R)
    (fun _ _ => ((hp.mul hφ).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ?_ (integrable_const _) ?_
  · intro s hs
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico)] with x hx
    exact hr _ ⟨hs, fun j => (hx j trivial).1, fun j => (hx j trivial).2.le⟩
  · exact ae_of_all _ fun _ =>
      ((hp.mul hφ).comp (continuous_id.prodMk continuous_const)).continuousOn

theorem slab_top (h : Continuous φ) (T : ℝ) : MemLp φ ∞ (cellSlab d T) := by
  obtain ⟨R,hR⟩ := continuous_cell_bound h T
  exact memLp_top_of_bound h.aestronglyMeasurable R
    ((Measure.ae_prod_iff_ae_ae (measurableSet_le h.norm.measurable measurable_const)).mpr hR)

theorem moving_integrable (hp : SelectedDensity r p T c B C) (hC : 0 ≤ C)
    (hT : 0 ≤ T) (he : Orthonormal ℝ e) (hF : BoundedDivergence F f e)
    (hk : NegSobolev κ) (hφ : ContDiff ℝ ∞ φ) (σ : ℝ) :
    IntervalIntegrable (movingFlux κ F e p σ φ) volume 0 T := by
  have hr := selected_reference hp hC
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
  unfold IntegrableOn movingFlux cellFluxAction
  refine integrable_finset_sum univ fun j _ => ?_
  have hψ := smooth_cell_partial hφ j
  have hi := ((velocity_integrable hr he hF hk j).mul_of_top_right hr.cell_top).mul_of_top_left
    (slab_top hψ.continuous T)
  have hu := (hr.cell_top.integrable le_top).mul_of_top_left
    (slab_top (smooth_cell_partial hψ j).continuous T)
  exact hi.integral_prod_left.add (hu.integral_prod_left.const_mul σ)

end SingularFlow

end JabinWang
