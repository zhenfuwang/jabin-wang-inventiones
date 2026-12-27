import JabinWang.EnergyIncrement
import JabinWang.EnergyWork
import JabinWang.TangentBalance
import JabinWang.InviscidReferenceBalance

/-!
# Energy identity for a pair of weak transport and diffusion equations
-/

namespace JabinWang
open MeasureTheory Filter Real Finset
open Set (Icc Ioc Ico Ioo)
open scoped ENNReal Topology RealInnerProductSpace

namespace FlowEnergy

open Inviscid

variable {d : ℕ} {s t T σ τ c b B C M L R S B' C' : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {K : Fin d → Cell d → ℝ} {f D : Cell d → ℝ}
  {p q a z : ℝ × Cell d → ℝ} {P Q : ℝ → Fin d → Cell d → ℝ}
  {h : ℕ → ℝ}

omit [InnerProductSpace ℝ E] in
private theorem interior (hp : RegularDensity p P c B C) (hq : RegularDensity q Q b B' C')
    (ha : SourceControl F a R) (hz : SourceControl F z S)
    (hf : Integrable (fun x => ‖F x‖) (torusVolume d))
    (he : HeatBalance p a P τ T) (he' : HeatBalance q z Q σ T) (hs : s ∈ Ico 0 T) :
    energy p q s - energy p q 0 = ∫ t in (0 : ℝ)..s, 2 * work p q a z P Q τ σ t := by
  obtain ⟨hh,ht⟩ := averageScale_spec hs.2
  have hpos (n) := (hh n).1.1
  have hl := work_limit hp hq ha hz hf τ σ hpos ht hs.1
  rw [intervalIntegral.integral_const_mul]
  refine tendsto_nhds_unique_of_eventuallyEq
    ((energy_limit hp hq hpos ht s).sub (energy_limit hp hq hpos ht 0))
    (hl.limit.const_mul 2) (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [increment hp hq (hpos n) hs.1]
  apply congrArg (fun z : ℝ => 2 * z)
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le hs.1]
  intro t htt
  exact averaged_work hp hq ha hz he he' (hpos n) htt.1
    ((add_le_add_right htt.2 _).trans (hh n).2)

omit [InnerProductSpace ℝ E] in
/-- The density difference has an exact square balance. This includes
the initial and terminal times and allows either diffusivity to vanish. -/
theorem balance (hp : RegularDensity p P c B C) (hq : RegularDensity q Q b B' C')
    (ha : SourceControl F a R) (hz : SourceControl F z S)
    (hf : Integrable (fun x => ‖F x‖) (torusVolume d))
    (he : HeatBalance p a P τ T) (he' : HeatBalance q z Q σ T) (hT : 0 < T) :
    IntegralBalance (energy p q) (fun t => 2 * work p q a z P Q τ σ t) T := by
  obtain ⟨hh,ht⟩ := averageScale_spec (show (0:ℝ) < T from hT)
  have hi := ((work_limit hp hq ha hz hf τ σ (fun n => (hh n).1.1) ht hT.le).integrable).const_mul 2
  have hc := intervalIntegral.continuousOn_primitive_interval' hi Set.left_mem_uIcc
  rw [Set.uIcc_of_le hT.le] at hc
  have heq : (fun t => energy p q t - energy p q 0) =ᵐ[volume.restrict (Icc 0 T)]
      fun t => ∫ u in (0 : ℝ)..t, 2 * work p q a z P Q τ σ u := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t hst
    exact interior hp hq ha hz hf he he' ⟨hst.1.le,hst.2⟩
  have hb := Measure.eqOn_Icc_of_ae_eq volume hT.ne heq
    ((energy_continuous hp hq).sub continuous_const).continuousOn hc
  exact ⟨hi,fun _ hs => hb hs⟩

noncomputable def rate (e : Fin d → E) (F : Cell d → E) (f : Cell d → ℝ)
    (K : Fin d → Cell d → ℝ) (D : Cell d → ℝ) (p q : ℝ × Cell d → ℝ)
    (P Q : ℝ → Fin d → Cell d → ℝ) (τ σ t : ℝ) : ℝ :=
  2 * work p q (transportSource e F f K D p P) (transportSource e F f K D q Q) P Q τ σ t

theorem of_flux (e : OrthonormalBasis (Fin d) ℝ E)
    (hp : RegularDensity p P c B C) (hq : RegularDensity q Q b B' C')
    (hF : BoundedDivergence F f e) (hk : IntegrableKernel K D)
    (hT : 0 < T) (he : FunctionFluxEquation K F (Function.curry p) e τ T)
    (he' : FunctionFluxEquation K F (Function.curry q) e σ T) :
    IntegralBalance (energy p q) (rate e F f K D p q P Q τ σ) T := by
  have hn := norm_le_sum_abs_inner_of_expansion e.orthonormal (fun v => by
    simpa only [real_inner_comm v] using (e.sum_repr' v).symm)
  have hi := hF.distributional.tests.integrable_norm measurable_id hF.measurable hn
  obtain ⟨_,ha⟩ := transport_control e hF hk hp
  obtain ⟨_,hz⟩ := transport_control e hF hk hq
  exact balance hp hq ha hz hi
    (heat_balance_of_flux e.orthonormal hF hk hp ha.locally_integrable hT he)
    (heat_balance_of_flux e.orthonormal hF hk hq hz.locally_integrable hT he') hT

end FlowEnergy

end JabinWang
