import JabinWang.JFA.LocalChaos
import JabinWang.JFA.TensorStart
import JabinWang.JFA.Empirical

/-!
# Particle rates for independent initial data

When all diffusivities agree, the specific entropy at time t is at
most 2 (exp(Rt) - 1) / N. The same constructed solution gives uniform
convergence of all fixed marginals without a further hypothesis on its
time slices.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {μ ν : Measure (Phase V)} {d N : ℕ} {e : OrthonormalBasis (Fin d) ℝ V}
    {f : Phase V → ℝ} {X G : Phase V → V} {q : ℝ → Phase V → ℝ}
    {Y : Point V → V} {S : ℝ → Phase V → V}
    {u : ∀ n : ℕ, (Fin n → Phase V) → ℝ}
    {P : ∀ n : ℕ, ℝ → (Fin n → Phase V) → ℝ}
    {U : ∀ n : ℕ, ℝ → (Fin n → Phase V) → Fin n → V}
    {K : V → V → V} {B : ∀ n : ℕ, Boundary (Fin n → Phase V)}
    {τ : ℕ → ℝ} {r σ T δ θ : ℝ}
    {R t : ℝ}

structure IndependentLimit (μ : Measure (Phase V)) (K : V → V → V)
    (e : OrthonormalBasis (Fin d) ℝ V) (f : Phase V → ℝ) (q : ℝ → Phase V → ℝ)
    (P : ∀ n : ℕ, ℝ → (Fin n → Phase V) → ℝ)
    (U : ∀ n : ℕ, ℝ → (Fin n → Phase V) → Fin n → V)
    (σ r T R : ℝ) (B : ∀ n : ℕ, Boundary (Fin n → Phase V) := fun _ => .free _) :
    Prop extends ParticleLimit μ K e q (fun n => productDensity n f) P U (fun _ => σ) r T B where
  estimate : ∀ n : ℕ, 0 < n → ∀ t ∈ Icc 0 T, particleKL μ (P n t) (q t) ≤
    ENNReal.ofReal (2 * (Real.exp (R*t) - 1) / n)

variable [SigmaFinite μ]

omit [BorelSpace V] [FiniteDimensional ℝ V] in
theorem ParticleLimit.zero_initial
    (h : ParticleLimit μ K e q (fun n => productDensity n f) P U τ r T B)
    (hf : Density μ f) (he : q 0 =ᵐ[μ] f) (hn : 0 < N) :
    particleKL μ (P N 0) (q 0) = 0 := by
  rw [(h.solutions N hn).initial,particle_congr _ he,hf.tensor_relative]

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [BorelSpace V] [FiniteDimensional ℝ V]
  [SigmaFinite μ] in
theorem independent_error (h0 : particleKL μ (P N 0) (q 0) = 0)
    (he : particleKL μ (P N t) (q t) ≠ ∞ ∧
      (particleKL μ (P N t) (q t)).toReal + 2 / N ≤
        Real.exp (R*t) * ((particleKL μ (P N 0) (q 0)).toReal + 2 / N)) :
    particleKL μ (P N t) (q t) ≤ ENNReal.ofReal (2 * (Real.exp (R*t) - 1) / N) := by
  obtain ⟨hfin,h⟩ := he
  rw [h0,ENNReal.toReal_zero,zero_add] at h
  rw [← ENNReal.ofReal_toReal hfin]
  apply ENNReal.ofReal_le_ofReal
  exact (le_sub_iff_add_le.mpr h).trans_eq (by ring)

namespace IndependentLimit
variable (h : IndependentLimit μ K e f q P U σ r T R B)
include h

omit [FiniteDimensional ℝ V] [BorelSpace V] [SigmaFinite μ] in
theorem symmetric (hn : 0 < N) (ht : 0 ≤ t) :
    ExchangeableDensity μ (P N t) :=
  (h.solutions N hn).symmetry (productDensity_exchangeable _ _ _) t ht

omit [FiniteDimensional ℝ V] [BorelSpace V] [SigmaFinite μ] in
theorem fixed (j : ℕ) (hj : 0 < j) :
    Tendsto (fun n => uniformMarginal μ j (P n) q T) atTop (𝓝 0) :=
  h.toParticleLimit.fixed (Eventually.of_forall fun _ => productDensity_exchangeable _ _ _) j hj

omit [FiniteDimensional ℝ V] [BorelSpace V] in
theorem marginal (hn : 0 < N) (ht : t ∈ Icc 0 T) (hq : Density μ (q t)) {j : ℕ} (hj : 0 < j) :
    marginalError μ j (P N t) (q t) ≤
      (2 * j * ENNReal.ofReal (2 * (Real.exp (R*t) - 1) / N)) ^ (1 / 2 : ℝ) := by
  have hp := ((h.solutions N hn).data T (ht.1.trans ht.2)).path.density t ht
  have he := h.estimate N hn t ht
  have hd := dominated_of_particleKL hp hq (ne_of_lt (he.trans_lt ENNReal.ofReal_lt_top))
  exact (marginal_bound hq hd hj (h.symmetric hn ht.1)).trans
    (ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left he (by positivity)) (by norm_num))

end IndependentLimit


end
end JabinWang.JFA
