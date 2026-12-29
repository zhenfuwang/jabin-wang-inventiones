import JabinWang.JFA.InitialFamily

/-!
# Transferring the initial estimates to the constructed solutions

Only a null-set change separates the input density from the initial
trace of the continuous Vlasov solution. The particle traces agree
pointwise with the input data. This transfers both relative entropy
and the moment required for vanishing diffusivity.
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

variable [SigmaFinite μ]

omit [FiniteDimensional ℝ V] [BorelSpace V] in
theorem InitialFamily.converges (h : InitialFamily μ f u τ σ r)
    (hm : μ ≪ ν) (hf : Density μ f) (hq : DensityPath μ q T)
    (hr : ReferenceEstimates μ ν f X G q Y S σ T δ θ)
    (hzero : σ = 0 → VanishingStart μ f X G u τ)
    (hs : ∀ n, 0 < n → LiouvilleSolution μ K e (u n) (P n) (U n) (τ n) r (B n))
    (hequal : Tendsto (fun n => particleKL μ (P n 0) (q 0)) atTop (𝓝 0) →
      (∀ᶠ n in atTop, τ n = σ) → Chaos μ P q T)
    (hgeneral : Tendsto (fun n => particleKL μ (P n 0) (q 0)) atTop (𝓝 0) →
      (σ = 0 → VanishingData μ P S T) → Chaos μ P q T) :
    ParticleLimit μ K e q u P U τ r T B := by
  have h0 : Tendsto (fun n => particleKL μ (P n 0) (q 0)) atTop (𝓝 0) := by
    apply h.relative.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [(hs n hn).initial,particle_congr _ (hm.ae_le hr.initial)]
  refine ⟨hs,?_⟩
  by_cases hσ : σ = 0
  · rcases hzero hσ with ht|⟨k,hk,C,hC,D,hi,hb⟩
    · exact hequal h0 (by simpa only [hσ] using ht)
    obtain ⟨F,_,hpoly,_⟩ := hr.phase_polynomial hf hq hσ hk hC hi
    refine hgeneral h0 (fun _ => ⟨k,hk,_,D,hpoly,?_⟩)
    filter_upwards [hb,eventually_gt_atTop 0] with n hN hn
    simp only [laws,(hs n hn).initial]
    exact hN
  exact hgeneral h0 (fun h' => (hσ h').elim)

omit [FiniteDimensional ℝ V] [BorelSpace V] [SigmaFinite μ] in
theorem weak_data_of_solutions
    (hs : ∀ n, 0 < n → LiouvilleSolution μ K e (u n) (P n) (U n) (τ n) r (B n))
    (hT : 0 ≤ T) :
    ∀ᶠ n in atTop, WeakData (particles n V) (iid μ n) e (P n) (particleDrift Prod.fst K n)
      (U n) (τ n) T (B n) :=
  (eventually_gt_atTop 0).mono fun n hn => (hs n hn).data T hT


end
end JabinWang.JFA
