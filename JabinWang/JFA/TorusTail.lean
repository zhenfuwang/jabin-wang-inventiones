import JabinWang.JFA.TorusTests
import JabinWang.JFA.TorusWeight
import JabinWang.JFA.SiteDissipation

/-!
# Entropy tails and Fisher information for the periodic problem
-/

namespace JabinWang.JFA.TorusCell
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {C : TorusCell V} {dx dv : Measure V} [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure]
  {d : ℕ} {e : OrthonormalBasis (Fin d) ℝ V}
  {q : ℝ → Phase V → ℝ} {K : V → V → V} {X : Point V → V} {S : ℝ → Phase V → V}
  {σ T δ θ M : ℝ}

section Motion
variable {W : Phase V → ℝ} {L β : ℝ}
  (hW : SmoothWeight (C.phase dx dv) (W ∘ freeze V) L β)
include hW

omit [BorelSpace V] [FiniteDimensional ℝ V] [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure] in
theorem motion : WeightMotion (single V) C.faces (C.phase dx dv) (W ∘ freeze V) β := by
  refine ⟨?_,fun _ => hW.toTailWeight⟩
  intro x y h t
  refine Eventually.of_forall fun w => Finset.sum_congr rfl fun i _ => ?_
  change W (0,w.2.2 + (y.2 - x.2)) = W (0,w.2.2)
  rw [h.2.2.2,sub_self,add_zero]

omit [BorelSpace V] [FiniteDimensional ℝ V] [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure] in
theorem joint_motion (N : ℕ) :
    WeightMotion (particles N V) (C.jointFaces N) (C.phase dx dv) (W ∘ freeze V) β := by
  refine ⟨?_,fun _ => hW.toTailWeight⟩
  intro x y h t
  refine Eventually.of_forall fun w => Finset.sum_congr rfl fun i _ => ?_
  change W (0,(w.2 i).2 + ((y i).2 - (x i).2)) = W (0,(w.2 i).2)
  rw [(h i).2.2.2,sub_self,add_zero]

end Motion

namespace Strong
variable (hK : BoundedForce K M) (hq : C.Strong dx dv K e q X S σ T δ θ)
include hK hq

theorem single_tail {p : ℝ → Phase V → ℝ} {U : ℝ → Phase V → V}
    (h : C.VlasovData dx dv K e p U σ T)
    (h0 : densityKL (C.phase dx dv) (p 0) (q 0) ≠ ∞) :
    TailControl (C.phase dx dv) (C.phase dx dv) oneSite p T := by
  obtain ⟨W,L,β,δ',θ',hW,he⟩ := hq.weight
  have hf := hq.path.density 0 (left_mem_Icc.mpr hq.positive.le)
  have hk : LogPair (C.phase dx dv) (p 0) (siteProd oneSite (q 0)) := by
    rw [show siteProd oneSite (q 0) = q 0 by funext z; simp [siteProd,oneSite]]
    exact logPair_of_finite h.entropy.initial hf h.entropy.finite h0
  have hi := (initial_weight (sites_one _) hf hW.toTailWeight he hk).1
  exact (h.weak hK hq.positive.le).tail h.entropy hW (motion hW) hK.nonneg (fun s hs z _ =>
    (hK.meanDrift_bound (q := p) measurable_fst (h.path.density s hs)).1 z) hi

theorem particle_tail {N : ℕ} {p : ℝ → (Fin N → Phase V) → ℝ}
    {U : ℝ → (Fin N → Phase V) → Fin N → V} {τ : ℝ}
    (hn : 0 < N) (h : C.LiouvilleData dx dv K e p U τ T)
    (h0 : particleKL (C.phase dx dv) (p 0) (q 0) ≠ ∞) :
    TailControl (iid (C.phase dx dv) N) (C.phase dx dv) (fun z i => z i) p T := by
  obtain ⟨W,L,β,δ',θ',hW,he⟩ := hq.weight
  have hf := hq.path.density 0 (left_mem_Icc.mpr hq.positive.le)
  have hk := logPair_of_finite h.entropy.initial (hf.tensor N) h.entropy.finite
    (finite_of_particleKL h0)
  have hi := (initial_weight (sites_particles _ N) hf hW.toTailWeight he hk).1
  exact (h.weak hK hq.positive.le hn).tail h.entropy hW (joint_motion hW N) hK.nonneg
    (fun s _ z i => hK.particleDrift_le Prod.fst hn s z i) hi

theorem boundedDissipation {p : ∀ N : ℕ, ℝ → (Fin N → Phase V) → ℝ}
    {U : ∀ N : ℕ, ℝ → (Fin N → Phase V) → Fin N → V} {τ : ℕ → ℝ}
    (h : ∀ᶠ N in atTop, C.LiouvilleData dx dv K e (p N) (U N) (τ N) T)
    (ht : Tendsto τ atTop (𝓝 σ))
    (h0 : Tendsto (fun N => particleKL (C.phase dx dv) (p N 0) (q 0)) atTop (𝓝 0)) :
    BoundedDissipation (C.phase dx dv) p U τ T := by
  obtain ⟨W,L,β,δ',θ',hW,he⟩ := hq.weight
  have hf := hq.path.density 0 (left_mem_Icc.mpr hq.positive.le)
  refine ⟨2 * (1 + (1 + θ') / δ' + (β + T * travelCost L M (σ+1) T)),?_⟩
  filter_upwards [eventually_gt_atTop 0,h,h0.eventually (gt_mem_nhds zero_lt_one),
    ht.eventually (gt_mem_nhds (lt_add_one σ))] with N hn hN hi hτ
  exact particle_dissipation_on hK hf hn hN.entropy (hN.weak hK hq.positive.le hn)
    hq.positive hW (joint_motion hW N) he hτ.le hi

end Strong

end
end JabinWang.JFA.TorusCell
