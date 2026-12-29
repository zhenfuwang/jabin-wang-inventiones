import JabinWang.JFA.SobolevWeight
import JabinWang.JFA.TailComparison

/-!
# Theorem 1 of Jabin and Wang, JFA 2016

Weak-strong comparison on Euclidean phase space. The proof uses only
the endpoint exponents 1 and ∞ in the spatial Sobolev hypotheses.
It applies at all weak traces and requires no smallness of the entropy.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {d : ℕ} {e : OrthonormalBasis (Fin d) ℝ V}
  {dx dv : Measure V} [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure]
  {q : ℝ → Phase V → ℝ} {K : V → V → V} {X : Point V → V} {S : ℝ → Phase V → V}
  {σ T δ θ M t : ℝ}
  (hK : BoundedForce K M) (hq : StrongVlasov (dx.prod dv) K e q X S σ T)
  (hc : TestContinuity (dx.prod dv) q T) (hi : GradientMass (dx.prod dv) q X S T)
  (hs : ScoreBound (dx.prod dv) q S δ θ T)
  {p : ℝ → Phase V → ℝ} {U : ℝ → Phase V → V}
  (h : WeakVlasov (dx.prod dv) K p U σ T) (hp : Dissipates (dx.prod dv) p (singleScore U) σ T)

include hK hq hc hi hs h hp

/-- Quantitative weak-strong comparison for every finite initial KL divergence. -/
theorem theorem1 (h0 : densityKL (dx.prod dv) (p 0) (q 0) ≠ ∞) (ht : t ∈ Icc 0 T) :
    densityKL (dx.prod dv) (p t) (q t) ≠ ∞ ∧ (densityKL (dx.prod dv) (p t) (q t)).toReal ≤
      Real.exp (rate M δ θ * t) * (densityKL (dx.prod dv) (p 0) (q 0)).toReal := by
  have hw := (hq.weight hc hi).single_tail hK
    (hq.path.density 0 (left_mem_Icc.mpr hq.positive.le)) h hp h0
  exact theorem1_sobolev hK hq hc hs h hp hw h0 ht

/-- The same inequality as a statement about extended real entropies. -/
theorem theorem1_extended (ht : t ∈ Icc 0 T) :
    densityKL (dx.prod dv) (p t) (q t) ≤
      ENNReal.ofReal (Real.exp (rate M δ θ * t)) * densityKL (dx.prod dv) (p 0) (q 0) := by
  by_cases hf : densityKL (dx.prod dv) (p 0) (q 0) = ∞
  · rw [hf,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne']
    exact le_top
  obtain ⟨htf,hb⟩ := theorem1 hK hq hc hi hs h hp hf ht
  have hl := ENNReal.ofReal_le_ofReal hb
  rwa [ENNReal.ofReal_toReal htf,ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_toReal hf] at hl

/-- Coincidence almost everywhere in space, simultaneously for all times. -/
theorem weak_strong_uniqueness (h0 : p 0 =ᵐ[dx.prod dv] q 0) :
    ∀ t ∈ Icc 0 T, p t =ᵐ[dx.prod dv] q t := by
  have he (s) (hs' : s ∈ Icc 0 T) :
      densityKL (dx.prod dv) (p s) (q s) = 0 ↔ p s =ᵐ[dx.prod dv] q s :=
    densityKL_eq_zero_iff (h.path.density _ hs').ae_nonneg (hq.path.density _ hs').ae_nonneg
      (h.path.density _ hs').mass (hq.path.density _ hs').mass
  intro t ht
  have hb := theorem1_extended hK hq hc hi hs h hp ht
  rw [(he 0 (left_mem_Icc.mpr hq.positive.le)).mpr h0,mul_zero] at hb
  exact (he t ht).mp (nonpos_iff_eq_zero.mp hb)

end
end JabinWang.JFA
