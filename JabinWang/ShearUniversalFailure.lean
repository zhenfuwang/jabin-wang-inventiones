import JabinWang.ShearUniversalSolvability

/-!
# One exceptional family for all positive viscosities and interactions
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Concentration EnergyTest
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear

open Green

variable {m N : ℕ} {T σ θ s t A B C D : ℝ} {g u : Cell m → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {F H : Cell (m+1) → E} {f : Cell (m+1) → ℝ}
  {κ τ : KernelDistribution (m+1)} {K : Fin m → Cell (m+1) → ℝ}
  {p : State N m → ℝ} {ρ : ℝ → State N m → ℝ} {w : Fin N → Slab N m → E}
  {η : ℝ → ℝ} {μ : Measure (Slab N m)}

open EntropyTests

variable {a b : ℝ}

/-- The initial laws are selected before the velocity and the kernel.
The first obstruction applies directly to weak probability solutions.
The second only requires a form bound on the background. -/
theorem universal_failure (hg : Measurable g) (hi : Integrable g (torusVolume m))
    (h : ¬ ExponentialCost g) (ha : 0 < a) (ha' : a ≤ 1)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E) :
    ∃ p : ∀ N, State N m → ℝ,
      Tendsto (fun N => absoluteKL (base N m) (p N)) atTop (𝓝 0) ∧
      Tendsto (fun N => eLpNorm (p N - fun _ => (1:ℝ)) 1 (base N m)) atTop (𝓝 0) ∧
      ∀ N, 0 < N → NearUniform (p N) a ∧
        ∀ T : ℝ, 0 < T → ∀ σ : ℝ, 0 < σ →
          ∀ κ K B, TransverseKernel (m := m) κ K B →
            (∀ F A, StronglyMeasurable F → TransverseField F e A → SiteBound F g →
              ¬ ∃ ρ, ProbabilityData ρ T ∧ CompactParticleEquation ρ e F κ σ T ∧
                ρ 0 =ᵐ[base N m] p N) ∧
            (NegSobolev κ → NegSobolev (kernelDiv κ) →
              ∀ H f A, Perturbation g H e f A →
              ¬ ∃ ρ, EntropySolution ρ e (field e g + H) f κ σ T ∧
                ρ 0 =ᵐ[base N m] p N) := by
  have hm : 1 < m := by
    by_contra! he
    exact h (exponential_low (by omega) hg hi)
  obtain ⟨u,h₁,h₂,hu⟩ := exceptional_labels hm hi h ha ha'
  refine ⟨fun N => labelDensity N u,h₁,h₂,fun N hN => ?_⟩
  obtain ⟨hp,hc⟩ := hu N hN
  have hn : ¬ Admissible (labelDensity N u) g 1 1 := fun hv =>
    hc ⟨0,hN⟩ ((admissible_cost_iff hm hp.finite hg hi).mp hv _)
  refine ⟨hp,fun T hT σ hσ κ K B hK => ?_⟩
  constructor
  · rintro F A hF ht hb ⟨ρ,hq,he,h₀⟩
    exact hn (hb.necessary hT hσ e hF ht hK hg hi hp.finite hq he h₀)
  intro hk hd H f A hH hv
  exact hn ((transverse_criterion hN hT hσ le_rfl e hk hd hK hH hp.finite).2.mp hv)

end Shear

end

end JabinWang
