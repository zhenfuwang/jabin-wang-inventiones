import JabinWang.JFA.TorusProposition2
import JabinWang.JFA.PhaseScore

/-!
# The particle and reference data before solving the equations

The initial laws may be correlated. A finite moment of any positive
order suffices for the existence theorem. In the regime of vanishing
diffusion, the additional uniform moment is indexed by the exponent
of the polynomial bound on the initial phase score.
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

structure InitialFamily (μ : Measure (Phase V)) (f : Phase V → ℝ)
    (u : ∀ n : ℕ, (Fin n → Phase V) → ℝ) (τ : ℕ → ℝ) (σ r : ℝ) : Prop where
  order : 0 < r
  density : ∀ n, 0 < n → Density (iid μ n) (u n)
  entropy : ∀ n, 0 < n → Integrable (fun z => u n z * Real.log (u n z)) (iid μ n)
  moment : ∀ n, 0 < n → Integrable (particleMoment r) (lawOfDensity (iid μ n) (u n))
  nonneg : ∀ n, 0 < n → 0 ≤ τ n
  diffusion : Tendsto τ atTop (𝓝 σ)
  relative : Tendsto (fun n => particleKL μ (u n) f) atTop (𝓝 0)

/-- The deterministic case is included without a polynomial hypothesis. -/
def VanishingStart (μ : Measure (Phase V)) (f : Phase V → ℝ) (X G : Phase V → V)
    (u : ∀ n : ℕ, (Fin n → Phase V) → ℝ) (τ : ℕ → ℝ) :=
  (∀ᶠ n in atTop, τ n = 0) ∨
    ∃ k > 0, ∃ C ≥ 0, ∃ D : ℝ,
      (∀ᵐ z ∂μ, phaseScore f X G z ≤ C * (1 + ‖z.1‖^k + ‖z.2‖^k)) ∧
        ∀ᶠ n in atTop, Integrable (particleMoment k) (lawOfDensity (iid μ n) (u n)) ∧
          (∫ z, particleMoment k z ∂lawOfDensity (iid μ n) (u n)) ≤ D * n

/-- Existence and convergence for the same family of solutions.
The particle solutions exist beyond the local reference interval. -/
structure ParticleLimit (μ : Measure (Phase V)) (K : V → V → V)
    (e : OrthonormalBasis (Fin d) ℝ V) (q : ℝ → Phase V → ℝ)
    (u : ∀ n : ℕ, (Fin n → Phase V) → ℝ)
    (P : ∀ n : ℕ, ℝ → (Fin n → Phase V) → ℝ)
    (U : ∀ n : ℕ, ℝ → (Fin n → Phase V) → Fin n → V)
    (τ : ℕ → ℝ) (r T : ℝ) (B : ∀ n : ℕ, Boundary (Fin n → Phase V) := fun _ => .free _) :
    Prop where
  solutions : ∀ n, 0 < n → LiouvilleSolution μ K e (u n) (P n) (U n) (τ n) r (B n)
  chaos : Chaos μ P q T

omit [FiniteDimensional ℝ V] [BorelSpace V] [InnerProductSpace ℝ V] in
theorem InitialFamily.limit_nonneg (h : InitialFamily μ f u τ σ r) : 0 ≤ σ :=
  ge_of_tendsto h.diffusion ((eventually_gt_atTop 0).mono h.nonneg)

omit [FiniteDimensional ℝ V] [BorelSpace V] in
theorem ParticleLimit.fixed (h : ParticleLimit μ K e q u P U τ r T B)
    (he : ∀ᶠ n in atTop, ExchangeableDensity μ (u n)) (j : ℕ) (hj : 0 < j) :
    Tendsto (fun n => uniformMarginal μ j (P n) q T) atTop (𝓝 0) := by
  refine h.chaos.fixed ?_ j hj
  filter_upwards [he,eventually_gt_atTop 0] with n hn hn'
  exact fun t ht => (h.solutions n hn').symmetry hn t ht.1

omit [FiniteDimensional ℝ V] [BorelSpace V] in
theorem select_solutions (h : ∀ n, 0 < n → ∃ p w,
    LiouvilleSolution μ K e (u n) p w (τ n) r (B n)) :
    ∃ (P : ∀ n : ℕ, ℝ → (Fin n → Phase V) → ℝ)
      (U : ∀ n : ℕ, ℝ → (Fin n → Phase V) → Fin n → V),
      ∀ n, 0 < n → LiouvilleSolution μ K e (u n) (P n) (U n) (τ n) r (B n) := by
  have hh (n) : ∃ p w, 0 < n → LiouvilleSolution μ K e (u n) p w (τ n) r (B n) := by
    by_cases hn : 0 < n
    · obtain ⟨p,w,hpw⟩ := h n hn
      exact ⟨p,w,fun _ => hpw⟩
    exact ⟨0,0,fun h' => (hn h').elim⟩
  choose P U hU using hh
  exact ⟨P,U,hU⟩


end
end JabinWang.JFA
