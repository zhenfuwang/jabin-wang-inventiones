import JabinWang.JFA.TorusSobolev

/-!
# A second-order equation on the periodic lift

The phase volume on the covering space is infinite and the lifted
density has infinite total mass. Compact tests are nonetheless
integrable and determine the weak traces on that space.
-/

namespace JabinWang.JFA.TorusCell
open MeasureTheory Set Filter
open scoped ContDiff RealInnerProductSpace ENNReal Topology
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {C : TorusCell V} {dx dv : Measure V} [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure]
  {d : ℕ} {e : OrthonormalBasis (Fin d) ℝ V}
  {q : ℝ → Phase V → ℝ} {K : V → V → V} {X : Point V → V} {S : ℝ → Phase V → V}
  {σ T δ θ M : ℝ}

structure VlasovReference (C : TorusCell V) (dx dv : Measure V) (K : V → V → V)
    (e : OrthonormalBasis (Fin d) ℝ V) (q : ℝ → Phase V → ℝ)
    (X : Point V → V) (S : ℝ → Phase V → V) (σ T δ θ : ℝ) : Prop
    extends C.Sobolev dx dv q X S T where
  diffusion : 0 ≤ σ
  exponential : ScoreBound (C.phase dx dv) q S δ θ T
  equation : KineticPDE (single V) (dx.prod dv) e q
    (singleScore (meanDrift (C.phase dx dv) Prod.fst K q)) σ T

namespace VlasovReference
variable (h : C.VlasovReference dx dv K e q X S σ T δ θ)
  (hK : BoundedForce K M) {ψ : Point V → ℝ}
include h

omit [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure] [FiniteDimensional ℝ V] in
theorem gradient_measurable : Measurable (velocityGradient q S) :=
  h.path.measurable.smul h.score

omit [BorelSpace V] in
theorem local_density : LocallyIntegrable (Function.uncurry q) (cylinder (dx.prod dv) T) := by
  haveI : IsLocallyFiniteMeasure (cylinder (dx.prod dv) T) := by unfold cylinder; infer_instance
  obtain ⟨B,hB,hb⟩ := h.bounded
  refine (locallyIntegrable_const B).mono h.path.measurable.aestronglyMeasurable ?_
  filter_upwards [hb,cylinder_time (dx.prod dv) T] with u hu ht
  rw [Function.uncurry_apply_pair,Real.norm_of_nonneg ((h.path.density _ ht).nonneg _),
    Real.norm_of_nonneg hB]
  exact hu.1

include hK

theorem tested (hd : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) :
    Integrable (fun w => q w.1 w.2 * kineticOp (single V) e
      (singleScore (meanDrift (C.phase dx dv) Prod.fst K q)) σ ψ w) (cylinder (dx.prod dv) T) := by
  let a := meanDrift (C.phase dx dv) Prod.fst K q
  let D := fun u : Point V => ((1:ℝ),u.2.2,a u.1 u.2)
  let m := cylinder (dx.prod dv) T
  have hm : Measurable D := measurable_const.prodMk
    (measurable_snd.snd.prodMk (hK.mean_measurable h.path.measurable))
  have hc := hd.continuous_fderiv (by simp)
  have hq := h.local_density
  have ht : Integrable (fun w => q w.1 w.2 * fderiv ℝ ψ w (D w)) m := by
    let g := fun w : Point V => ‖fderiv ℝ ψ w‖ * (1 + ‖w.2.2‖ + M)
    have hg : Continuous g :=
      hc.norm.mul ((continuous_const.add continuous_snd.snd.norm).add continuous_const)
    have hs' : HasCompactSupport g := (hs.fderiv ℝ).norm.mul_right
    have hi : Integrable (fun w => q w.1 w.2 * g w) m :=
      hq.integrable_smul_right_of_hasCompactSupport hg hs'
    have he : Measurable (fun w => fderiv ℝ ψ w (D w)) :=
      (continuous_fst.clm_apply continuous_snd).measurable.comp (hc.measurable.prodMk hm)
    refine hi.mono (h.path.measurable.mul he).aestronglyMeasurable ?_
    filter_upwards [cylinder_time (dx.prod dv) T] with w hw
    have hb : ‖a w.1 w.2‖ ≤ M :=
      (hK.meanDrift_bound (q := q) measurable_fst (h.path.density w.1 hw)).1 _
    have hD : ‖D w‖ ≤ 1 + ‖w.2.2‖ + M := by
      change ‖((1:ℝ),w.2.2,a w.1 w.2)‖ ≤ _
      rw [Prod.norm_def,Prod.norm_def,norm_one]
      have hM := hK.nonneg
      exact max_le (by linarith [norm_nonneg w.2.2])
        (max_le (by linarith) (by linarith [norm_nonneg w.2.2]))
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (((fderiv ℝ ψ w).le_opNorm (D w)).trans
      ((mul_le_mul_of_nonneg_left hD (norm_nonneg _)).trans (le_abs_self _))) (norm_nonneg _)
  have hl : Integrable (fun w => q w.1 w.2 * laplacianTest (single V) e ψ w) m := by
    simp only [laplacianTest,Finset.mul_sum]
    refine integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => ?_
    exact hq.integrable_smul_right_of_hasCompactSupport
      (velocityTest_smooth _ _ _ (velocityTest_smooth _ _ _ hd)).continuous
      (velocityTest_compact _ _ _ (velocityTest_compact _ _ _ hs))
  refine (ht.add (hl.const_mul σ)).congr (ae_of_all _ fun u => ?_)
  change q u.1 u.2 * fderiv ℝ ψ u (D u) + σ * (q u.1 u.2 * laplacianTest (single V) e ψ u) =
    q u.1 u.2 * (fderiv ℝ ψ u (D u) + σ * laplacianTest (single V) e ψ u)
  ring

omit hK [BorelSpace V] in
theorem pairing_eq (hd : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    pairing (dx.prod dv) q ψ t - pairing (dx.prod dv) q ψ 0 =
      ∫ w, q w.1 w.2 * kineticOp (single V) e
        (singleScore (meanDrift (C.phase dx dv) Prod.fst K q)) σ ψ w ∂cylinder (dx.prod dv) t := by
  have hn : ∀ᵐ w ∂cylinder (dx.prod dv) t, 0 ≤ Function.uncurry q w :=
    (cylinder_time _ t).mono fun _ hw => (h.path.density _ (Icc_subset_Icc_right ht.2 hw)).nonneg _
  rw [h.equation ψ hd hs (Boundary.free_glued _) t ht,flow,density_integral h.path.measurable hn]
  rfl

theorem continuity : TestContinuity (dx.prod dv) q T := by
  intro φ hd hs
  obtain ⟨ψ,hψ,hc,he⟩ := spatial_test_cutoff h.positive.le hd hs
  let g := fun w : Point V => q w.1 w.2 * kineticOp (single V) e
    (singleScore (meanDrift (C.phase dx dv) Prod.fst K q)) σ ψ w
  have hi : Integrable g (cylinder (dx.prod dv) T) := h.tested hK hψ hc
  have ht : IntervalIntegrable (fun t => ∫ z, g (t,z) ∂dx.prod dv) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le h.positive.le]
    exact hi.integral_prod_left
  have hu := intervalIntegral.continuousOn_primitive_interval' ht left_mem_uIcc
  rw [uIcc_of_le h.positive.le] at hu
  refine ((continuousOn_const (c := pairing (dx.prod dv) q ψ 0)).add hu).congr fun t hst => ?_
  have hi' : Integrable g (cylinder (dx.prod dv) t) := by
    refine hi.mono_measure ?_
    rw [cylinder_eq,cylinder_eq]
    exact Measure.restrict_mono (prod_mono (Icc_subset_Icc_right hst.2) (Subset.refl _)) le_rfl
  have hf := h.pairing_eq hψ hc hst
  change _ = ∫ w, g w ∂cylinder (dx.prod dv) t at hf
  rw [cylinder,integral_prod _ hi'] at hf
  rw [intervalIntegral.integral_of_le hst.1,restrict_Ioc_eq_restrict_Icc,
    ← sub_eq_iff_eq_add'.mp hf]
  exact integral_congr_ae (ae_of_all _ fun z => (he t hst z).symm)

end VlasovReference

end
end JabinWang.JFA.TorusCell
