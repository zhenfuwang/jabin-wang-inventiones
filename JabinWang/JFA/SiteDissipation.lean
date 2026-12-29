import JabinWang.JFA.InitialWeight
import JabinWang.JFA.MovingDissipation
import JabinWang.JFA.SobolevComparison

/-!
# Dissipation with an admissible weight in any position domain
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {μ : Measure (Phase V)} [SigmaFinite μ]
  {K : V → V → V} {q : Phase V → ℝ} {M T τ : ℝ}
  {N : ℕ} {p : ℝ → (Fin N → Phase V) → ℝ}
  {U : ℝ → (Fin N → Phase V) → Fin N → V}
  (hK : BoundedForce K M) (hq : Density μ q) (hn : 0 < N)
  (hp : Dissipates (iid μ N) p U τ T)
include hK hq hn hp

theorem particle_dissipation_on {D : Boundary (Fin N → Phase V)}
    (h : KineticLaw (particles N V) (iid μ N) p (particleDrift Prod.fst K N) U τ T D)
    {W : Phase V → ℝ} {L β δ θ R : ℝ}
    (hT : 0 < T) (hW : SmoothWeight μ W L β)
    (hF : WeightMotion (particles N V) D μ W β)
    (he : ExponentialBound (lawOfDensity μ q) (excess q W) δ θ)
    (hτ : τ ≤ R) (h0 : particleKL μ (p 0) q < 1) :
    accumulated (laws (iid μ N) p) (fisher τ U) T ≤
      (2 * (1 + (1 + θ) / δ + (β + T * travelCost L M R T))) * N := by
  have hf := h0.trans_le (by exact le_top)
  have hk := logPair_of_finite hp.initial (hq.tensor N) hp.finite (finite_of_particleKL hf.ne)
  obtain ⟨hi,hb⟩ := initial_weight (sites_particles μ N) hq hW.toTailWeight he hk
  have hu := h.dissipation_bound hp hW hF hK.nonneg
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

end
end JabinWang.JFA
