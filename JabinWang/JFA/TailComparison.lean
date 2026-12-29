import JabinWang.JFA.InitialWeight
import JabinWang.JFA.MovingDissipation
import JabinWang.JFA.SobolevComparison

/-!
# Comparison based on a weight for the initial reference only

The construction now works for the weak solution independently of its
spatial moments. For a positive limiting diffusivity it also bounds
the total dissipation per particle.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {dx dv : Measure V} [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure]
  {K : V → V → V} {q : Phase V → ℝ} {M T σ τ : ℝ}
  (hK : BoundedForce K M) (hq : Density (dx.prod dv) q)

include hK hq

theorem WeightData.single_tail {p : ℝ → Phase V → ℝ} {U : ℝ → Phase V → V}
    (hw : WeightData (dx.prod dv) q)
    (h : WeakVlasov (dx.prod dv) K p U σ T)
    (hp : Dissipates (dx.prod dv) p (singleScore U) σ T)
    (h0 : densityKL (dx.prod dv) (p 0) q ≠ ∞) :
    TailControl (dx.prod dv) (dx.prod dv) oneSite p T := by
  obtain ⟨W,L,β,δ,θ,hW,he⟩ := hw
  have hk : LogPair (dx.prod dv) (p 0) (siteProd oneSite q) := by
    rw [show siteProd oneSite q = q by funext z; simp [siteProd,oneSite]]
    exact logPair_of_finite hp.initial hq hp.finite h0
  have hi := (initial_weight (sites_one (dx.prod dv)) hq hW.toTailWeight he hk).1
  exact h.tail hp hW (hW.freeMotion _) hK.nonneg (fun s hs z _ =>
    (hK.meanDrift_bound (q := p) measurable_fst (h.path.density s hs)).1 z) hi

section Particles

variable {N : ℕ} {p : ℝ → (Fin N → Phase V) → ℝ}
  {U : ℝ → (Fin N → Phase V) → Fin N → V}
  (hn : 0 < N) (h : WeakLiouville (dx.prod dv) K p U τ T)
  (hp : Dissipates (iid (dx.prod dv) N) p U τ T)
include hn h hp

theorem WeightData.particle_tail (hw : WeightData (dx.prod dv) q)
    (h0 : particleKL (dx.prod dv) (p 0) q ≠ ∞) :
    TailControl (iid (dx.prod dv) N) (dx.prod dv) (fun z i => z i) p T := by
  obtain ⟨W,L,β,δ,θ,hW,he⟩ := hw
  have hk := logPair_of_finite hp.initial (hq.tensor N) hp.finite (finite_of_particleKL h0)
  have hi := (initial_weight (sites_particles (dx.prod dv) N) hq hW.toTailWeight he hk).1
  exact h.tail hp hW (hW.freeMotion _) hK.nonneg (fun s _ z i => hK.particleDrift_le Prod.fst hn s z i) hi

theorem particle_dissipation {W : Phase V → ℝ} {L β δ θ R : ℝ}
    (hT : 0 < T) (hW : SmoothWeight (dx.prod dv) W L β)
    (he : ExponentialBound (lawOfDensity (dx.prod dv) q) (excess q W) δ θ)
    (hτ : τ ≤ R) (h0 : particleKL (dx.prod dv) (p 0) q < 1) :
    accumulated (laws (iid (dx.prod dv) N) p) (fisher τ U) T ≤
      (2 * (1 + (1 + θ) / δ + (β + T * travelCost L M R T))) * N := by
  have hf := h0.trans_le (by exact le_top)
  have hk := logPair_of_finite hp.initial (hq.tensor N) hp.finite (finite_of_particleKL hf.ne)
  obtain ⟨hi,hb⟩ := initial_weight (sites_particles (dx.prod dv) N) hq hW.toTailWeight he hk
  have hu := h.dissipation_bound hp hW (hW.freeMotion _) hK.nonneg
    (fun s _ z i => hK.particleDrift_le Prod.fst hn s z i) hi hT (sites_particles _ N)
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  have hkl := ENNReal.toReal_mono ENNReal.one_ne_top h0.le
  rw [particleKL,ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_one,
    div_le_iff₀ hN,one_mul] at hkl
  simp only [Fintype.card_fin] at hu hb
  have hv := hb.trans (add_le_add hkl
    (div_le_div_of_nonneg_right (add_le_add hkl le_rfl) he.positive.le))
  have hc : travelCost L M τ T ≤ travelCost L M R T := by
    unfold travelCost
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hτ (sq_nonneg _)) (by norm_num))
  have hh := mul_le_mul_of_nonneg_left (add_le_add (le_refl β)
    (mul_le_mul_of_nonneg_left hc hT.le)) hN.le
  refine hu.trans ((mul_le_mul_of_nonneg_left (add_le_add hv hh)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
  ring

end Particles

variable {p : ∀ N : ℕ, ℝ → (Fin N → Phase V) → ℝ}
  {U : ∀ N : ℕ, ℝ → (Fin N → Phase V) → Fin N → V} {τ : ℕ → ℝ}
  (h : ∀ᶠ N in atTop, WeakLiouville (dx.prod dv) K (p N) (U N) (τ N) T)
  (hp : ∀ᶠ N in atTop, Dissipates (iid (dx.prod dv) N) (p N) (U N) (τ N) T)
  (h0 : Tendsto (fun N => particleKL (dx.prod dv) (p N 0) q) atTop (𝓝 0))

include h hp h0

theorem WeightData.tails (hw : WeightData (dx.prod dv) q) :
    ∀ᶠ N in atTop, TailControl (iid (dx.prod dv) N) (dx.prod dv) (fun z i => z i) (p N) T := by
  filter_upwards [eventually_gt_atTop 0,h,hp,h0.eventually (gt_mem_nhds ENNReal.zero_lt_top)]
    with N hn hN hpN hf
  exact hw.particle_tail hK hq hn hN hpN hf.ne

theorem WeightData.boundedDissipation (hw : WeightData (dx.prod dv) q)
    (hT : 0 < T) (ht : Tendsto τ atTop (𝓝 σ)) :
    BoundedDissipation (dx.prod dv) p U τ T := by
  obtain ⟨W,L,β,δ,θ,hW,he⟩ := hw
  refine ⟨2 * (1 + (1 + θ) / δ + (β + T * travelCost L M (σ+1) T)),?_⟩
  filter_upwards [eventually_gt_atTop 0,h,hp,h0.eventually (gt_mem_nhds zero_lt_one),
    ht.eventually (gt_mem_nhds (lt_add_one σ))] with N hn hN hpN hf hτ
  exact particle_dissipation hK hq hn hN hpN hT hW he hτ.le hf

end
end JabinWang.JFA
