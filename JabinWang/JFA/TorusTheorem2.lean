import JabinWang.JFA.TorusMoment
import JabinWang.JFA.TorusComparison

/-!
# The periodic propagation of chaos theorem in all diffusion regimes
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

variable {p : ∀ N : ℕ, ℝ → (Fin N → Phase V) → ℝ}
  {U : ∀ N : ℕ, ℝ → (Fin N → Phase V) → Fin N → V} {τ : ℕ → ℝ}
  (hK : BoundedForce K M) (hq : C.Strong dx dv K e q X S σ T δ θ)
  (h : ∀ᶠ N in atTop, C.LiouvilleData dx dv K e (p N) (U N) (τ N) T)
include hK hq h

theorem reference_fisher (ht : Tendsto τ atTop (𝓝 0))
    (hv : VanishingData (C.phase dx dv) p S T) :
    BoundedReferenceFisher (C.phase dx dv) p S T := by
  obtain ⟨k,hk,A,B,hpoly,h0⟩ := hv
  let R := C.sizeFactor k * momentFactor d k M 1 T
  have hR := mul_nonneg (C.sizeFactor_pos k).le (momentFactor_pos d k M 1 T).le
  refine ⟨3*A^2 * (R * B) * T,?_⟩
  filter_upwards [eventually_gt_atTop 0,h,h0,ht.eventually (gt_mem_nhds zero_lt_one)]
    with N hn hN hi hu
  refine hpoly.fisher_of_moment hq.score hq.positive.le hN.path hk.le (B := R*B) ?_
  intro t hst
  obtain ⟨hj,hj'⟩ := hN.moment hn hK hk.le ⟨hN.entropy.nonneg,hu.le⟩ hi.1 hst
  exact ⟨hj,hj'.trans ((mul_le_mul_of_nonneg_left hi.2 hR).trans_eq (mul_assoc _ _ _).symm)⟩

theorem theorem2 (hz : ∀ a, K a a = 0) (ht : Tendsto τ atTop (𝓝 σ))
    (h0 : Tendsto (fun N => particleKL (C.phase dx dv) (p N 0) (q 0)) atTop (𝓝 0))
    (hvan : σ = 0 → VanishingData (C.phase dx dv) p S T) :
    Chaos (C.phase dx dv) p q T := by
  rcases hq.diffusion.eq_or_lt with hσ|hσ
  · exact theorem2_regime hK hq hz h ht h0
      (Or.inr (Or.inr ⟨hσ.symm,reference_fisher hK hq h (hσ.symm ▸ ht) (hvan hσ.symm)⟩))
  exact theorem2_positive hK hq hz h ht h0 hσ

end
end JabinWang.JFA.TorusCell
