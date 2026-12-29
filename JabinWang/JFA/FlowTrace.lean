import JabinWang.JFA.ParticleODE
import JabinWang.JFA.VolumeFlow
import JabinWang.JFA.WeakData

/-!
# Compact tests along deterministic configurations

Both endpoint terms and the transport action are integrated against
the initial law. A common spatial cutoff on the trajectories is unnecessary.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter Split
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section
open scoped ContDiff NNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {T t M : ℝ} {N d : ℕ} {z : ℝ → Fin N → Phase V} {K : V → V → V}
    {ψ : ℝ × (Fin N → Phase V) → ℝ} {e : OrthonormalBasis (Fin d) ℝ V}

theorem ParticleODE.joint_lip (h : ParticleODE K z T) :
    ∃ L, LipschitzOnWith L z (Icc 0 T) := by
  choose L hl using h.lip
  refine ⟨∑ i, L i,fun s hs r hr => edist_pi_le_iff.mpr fun i => ?_⟩
  exact (hl i hs hr).trans (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr
    (Finset.single_le_sum (f := L) (fun _ _ => zero_le _) (Finset.mem_univ i))) (zero_le _))

theorem ParticleODE.test (h : ParticleODE K z T) (e : OrthonormalBasis (Fin d) ℝ V)
    (hd : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (ht : t ∈ Icc 0 T) :
    (∫ s in Icc 0 t, kineticOp (particles N V) e (particleDrift Prod.fst K N) 0 ψ (s,z s)) =
      ψ (t,z t) - ψ (0,z 0) := by
  obtain ⟨L,hl⟩ := h.joint_lip
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hd (by simp)
  have hu := hC.comp_lipschitzOnWith
    (LipschitzWith.id.lipschitzOnWith.prodMk (hl.mono (Icc_subset_Icc_right ht.2)))
  refine (lipschitz_on_trace hu ht.1 ?_).2
  filter_upwards [restrict_time (ae_all_iff.mpr h.derivative) ht] with s hs
  have hz : HasDerivAt z ((particles N V).move (z s)
      (particleDrift Prod.fst K N s (z s))) s := hasDerivAt_pi.mpr hs
  rw [kineticOp,zero_mul,add_zero]
  exact (hd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id' s).prodMk hz)

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {m : Measure (Phase V)} [SigmaFinite m] {p : (Fin N → Phase V) → ℝ}

namespace VolumeFlow

def solves (D : VolumeFlow (iid m N)) (K : V → V → V) (T : ℝ) :=
  ∀ᵐ y ∂iid m N, ParticleODE K (fun s => (D.step s).fwd y) T

omit [SigmaFinite m] in
theorem pairing_eq (D : VolumeFlow (iid m N)) (hp : Density (iid m N) p)
    (t : ℝ) (hd : ContDiff ℝ ∞ ψ) :
    pairing (iid m N) (D.path p) ψ t =
      ∫ y, ψ (t,(D.step t).fwd y) ∂lawOfDensity (iid m N) p := by
  have hm : Measurable (fun y => ψ (t,y)) := hd.continuous.measurable.comp measurable_prodMk_left
  have h := integral_map (μ := lawOfDensity (iid m N) p) (D.step t).mp.measurable.aemeasurable
    hm.aestronglyMeasurable
  rw [(D.image hp t).map_eq] at h
  exact h

theorem integral_eq {D : VolumeFlow (iid m N)} (h : D.solves K T)
    (hp : Density (iid m N) p) (hd : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (ht : t ∈ Icc 0 T)
    (hi : Integrable (kineticOp (particles N V) e (particleDrift Prod.fst K N) 0 ψ)
      (flow (iid m N) (D.path p) t)) :
    pairing (iid m N) (D.path p) ψ t - pairing (iid m N) (D.path p) ψ 0 =
      ∫ w, kineticOp (particles N V) e (particleDrift Prod.fst K N) 0 ψ w
        ∂flow (iid m N) (D.path p) t := by
  haveI := hp.probability
  have hj (s : ℝ) : Integrable (fun y => ψ (s,(D.step s).fwd y)) (lawOfDensity (iid m N) p) := by
    obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hd.continuous
    exact Integrable.of_bound (hd.continuous.measurable.comp
      (measurable_const.prodMk (D.step s).mp.measurable)).aestronglyMeasurable C
        (ae_of_all _ fun _ => hC _)
  have hm := D.lift_image hp ht.1
  have hu := hm.integrable_comp_of_integrable hi
  rw [D.pairing_eq hp t hd,D.pairing_eq hp 0 hd,← integral_sub (hj t) (hj 0)]
  rw [← hm.map_eq] at hi ⊢
  rw [integral_map hm.measurable.aemeasurable hi.aestronglyMeasurable]
  refine Eq.trans ?_ (integral_prod_symm _ hu).symm
  apply integral_congr_ae
  have hac : lawOfDensity (iid m N) p ≪ iid m N := withDensity_absolutelyContinuous _ _
  filter_upwards [hac.ae_le h] with y hy
  exact (hy.test e hd hc ht).symm

end VolumeFlow


end
end JabinWang.JFA
