import JabinWang.FluidObservations

/-!
# Joint particle and inviscid limits for the periodic velocity equation
-/

namespace JabinWang
namespace Fluid

open MeasureTheory Set Filter SquareGreen
open scoped ContDiff Topology

noncomputable section

variable {f g : Scalar} {u : Velocity} {σ t : ℝ} {z : Point}


variable {N : ℕ} {T a c C δ : ℝ} {p : Scalar}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : ℝ → (Fin N → Cell 2) → ℝ}

variable {q : ∀ N : ℕ, ℝ → (Fin N → Cell 2) → ℝ}
  {e : Fin 2 → E} {ν ε : ℕ → ℝ}

/-- A single sequence of particle solutions controls both physical quantities
and the normalized vorticity law, up to and including the final time. -/
structure ParticleFamily (q : ∀ N : ℕ, ℝ → (Fin N → Cell 2) → ℝ)
    (e : Fin 2 → E) (u : Velocity) (T a C : ℝ) (ν ε : ℕ → ℝ) : Prop where
  law : ∀ N, 0 < N → ProductLaw (q N) e (normalized u a 0) (1/a) (ν N) T
  estimates : ∀ N, 0 < N → ProductEstimates (q N) (normalized u a) T C (ε N)
  observables : ∀ N, 0 < N → Observations (q N) u T a C (ε N)

/-- The observation times and unit tests may vary with the particle count. -/
structure FluidLimit (q : ∀ N : ℕ, ℝ → (Fin N → Cell 2) → ℝ)
    (u : Velocity) (T a : ℝ) (ε : ℕ → ℝ) : Prop where
  entropy : Tendsto (fun N => intervalKL (q N) (normalized u a) T) atTop (𝓝 0)
  empirical : Tendsto (fun N => intervalEmpiricalRisk (q N) (normalized u a) T) atTop (𝓝 0)
  marginal : ∀ m : ℕ → ℕ, (∀ᶠ N in atTop, 0 < m N) →
    Tendsto (fun N => (m N : ℝ) * ε N) atTop (𝓝 0) →
    Tendsto (fun N => intervalMarginalError (m N) (q N) (normalized u a) T) atTop (𝓝 0)
  tested : ∀ (s : ℕ → ℝ) (ψ : ℕ → Cell 2 → ℝ), (∀ᶠ N in atTop,
    s N ∈ Icc 0 T ∧ Measurable (ψ N) ∧ ∀ x, |ψ N x| ≤ 1) →
    Tendsto (fun N => vorticityMSE a 1 (q N (s N)) (fun x => curl u (s N,x)) (ψ N))
      atTop (𝓝 0) ∧
    ∀ i, Tendsto (fun N => velocityMSE a (q N (s N)) u (s N) i (ψ N)) atTop (𝓝 0)

theorem ParticleFamily.converges (h : ParticleFamily q e u T a C ν ε)
    (hε : Tendsto ε atTop (𝓝 0)) : FluidLimit q u T a ε := by
  obtain ⟨he,hp,hm⟩ := product_limits h.estimates hε
  refine ⟨he,hp,hm, fun s ψ hs => ?_⟩
  have hx (D : ℝ) : Tendsto (fun N => D * ε N) atTop (𝓝 0) := by
    simpa only [mul_zero] using hε.const_mul D
  have hb := hs.and (eventually_gt_atTop (0 : ℕ))
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hx (observableConstant C a)) ?_ ?_
    · filter_upwards [hb] with n hn
      exact integral_nonneg fun x =>
        mul_nonneg ((h.law n hn.2).limit.nonneg (s n) x) (sq_nonneg _)
    filter_upwards [hb] with n hn
    exact (h.observables n hn.2 _ hn.1.1 _ hn.1.2.1 hn.1.2.2).1
  intro i
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hx (probeBound i ^ 2 * observableConstant C a)) ?_ ?_
  · filter_upwards [hb] with n hn
    exact integral_nonneg fun x =>
      mul_nonneg ((h.law n hn.2).limit.nonneg (s n) x) (sq_nonneg _)
  filter_upwards [hb] with n hn
  exact (h.observables n hn.2 _ hn.1.1 _ hn.1.2.1 hn.1.2.2).2 i

theorem particleFamily_of_estimates
    (h : ∀ N : ℕ, 0 < N →
      (∃ ρ : ℝ → (Fin N → Cell 2) → ℝ, ProductLaw ρ e (normalized u a 0) (1/a) (ν N) T) ∧
      ∀ ρ : ℝ → (Fin N → Cell 2) → ℝ, ProductLaw ρ e (normalized u a 0) (1/a) (ν N) T →
        ProductEstimates ρ (normalized u a) T C (ε N) ∧ Observations ρ u T a C (ε N)) :
    ∃ q, ParticleFamily q e u T a C ν ε := by
  have hx (N : ℕ) : ∃ ρ : ℝ → (Fin N → Cell 2) → ℝ,
      0 < N → ProductLaw ρ e (normalized u a 0) (1/a) (ν N) T := by
    by_cases hn : 0 < N
    · obtain ⟨ρ,hρ⟩ := (h N hn).1
      exact ⟨ρ,fun _ => hρ⟩
    exact ⟨0,fun hN => (hn hN).elim⟩
  choose q hq using hx
  exact ⟨q,hq,fun N hn => ((h N hn).2 _ (hq N hn)).1,
    fun N hn => ((h N hn).2 _ (hq N hn)).2⟩

/-- The reference equation may be Euler. Only the approximating laws
require positive viscosity, with no lower bound uniform in N. -/
theorem Equation5.inviscid_limit (he : Equation5 u p σ T) (hu : SmoothVelocity u)
    (hp : Smooth p) (hT : 0 < T) (hσ : 0 ≤ σ) (e : OrthonormalBasis (Fin 2) ℝ E)
    (hm : ∀ t ∈ Icc 0 T, ∀ j, mean (u j) t = 0)
    (hpos : ∀ N, 0 < N → 0 < ν N) (hν : Tendsto ν atTop (𝓝 σ)) :
    ∃ a C q, 0 < a ∧ 0 < C ∧ (∀ t ∈ Icc 0 T, ∀ x, normalized u a t x ∈ Icc (1/2) (3/2)) ∧
      ParticleFamily q e u T a C ν (fun N => errorScale N σ (ν N)) ∧
      FluidLimit q u T a (fun N => errorScale N σ (ν N)) := by
  obtain ⟨a,ha,hr,hb⟩ := hu.choose_scale T
  obtain ⟨C,hC,h⟩ := he.uniform_particles hu hp hT hσ e hm ha (by norm_num) hr
  obtain ⟨q,hq⟩ := particleFamily_of_estimates (ν := ν) (ε := fun N => errorScale N σ (ν N))
    fun N hn => h N hn _ (hpos N hn)
  exact ⟨a,C,q,ha,hC,fun s hs x => ⟨hr.lower s hs x,hb s hs x⟩,
    hq,hq.converges (errorScale_tendsto hν)⟩

end

end Fluid

end JabinWang
