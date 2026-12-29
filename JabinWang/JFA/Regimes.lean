import JabinWang.JFA.UniformChaos

/-!
# The three diffusion regimes in the propagation of chaos limit

Only the unequal cases require a uniform integral estimate. In particular,
no moment condition on the weak solution enters the deterministic case.
-/

namespace JabinWang.JFA

open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section

variable {Z V : Type*} [MeasurableSpace Z] [NormedAddCommGroup V]
  {m : Measure Z} {p : ∀ N : ℕ, ℝ → (Fin N → Z) → ℝ}
  {U : ∀ N : ℕ, ℝ → (Fin N → Z) → Fin N → V} {S : ℝ → Z → V}
  {τ : ℕ → ℝ} {σ T : ℝ}

/-- Uniform dissipation per particle for a positive diffusion limit. -/
def BoundedDissipation (m : Measure Z) (p : ∀ N : ℕ, ℝ → (Fin N → Z) → ℝ)
    (U : ∀ N : ℕ, ℝ → (Fin N → Z) → Fin N → V) (τ : ℕ → ℝ) (T : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ N in atTop,
    accumulated (laws (iid m N) (p N)) (fisher (τ N) (U N)) T ≤ C * N

/-- For vanishing diffusion the reference score is integrated under
the weak law, not under the product measure. -/
def BoundedReferenceFisher (m : Measure Z) (p : ∀ N : ℕ, ℝ → (Fin N → Z) → ℝ)
    (S : ℝ → Z → V) (T : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ N in atTop,
    PathIntegrable (laws (iid m N) (p N)) (fisher 1 (tensorScore N S)) T ∧
    accumulated (laws (iid m N) (p N)) (fisher 1 (tensorScore N S)) T ≤ C * N

def DiffusionRegime (m : Measure Z) (p : ∀ N : ℕ, ℝ → (Fin N → Z) → ℝ)
    (U : ∀ N : ℕ, ℝ → (Fin N → Z) → Fin N → V) (S : ℝ → Z → V)
    (τ : ℕ → ℝ) (σ T : ℝ) : Prop :=
  (∀ᶠ N in atTop, τ N = σ) ∨ (0 < σ ∧ BoundedDissipation m p U τ T) ∨
    (σ = 0 ∧ BoundedReferenceFisher m p S T)

theorem mismatch_tendsto (hσ : 0 < σ) (h : Tendsto τ atTop (𝓝 σ)) :
    Tendsto (fun N => mismatch (τ N) σ) atTop (𝓝 0) := by
  have hl := ((h.sub_const σ).pow 2).div (h.const_mul (4 * σ)) (by positivity)
  simpa [mismatch] using hl

private theorem scaled_loss_tendsto {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) (C : ℝ) :
    Tendsto (fun N => c N * (C * N) / N) atTop (𝓝 0) := by
  have h : Tendsto (fun N => c N * C) atTop (𝓝 0) := by simpa using hc.mul_const C
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← mul_assoc, mul_div_cancel_right₀ _ (by exact_mod_cast hn.ne')]

variable [InnerProductSpace ℝ V]

theorem DiffusionRegime.small (h : DiffusionRegime m p U S τ σ T)
    (hn : ∀ᶠ N in atTop, 0 ≤ τ N) (ht : Tendsto τ atTop (𝓝 σ))
    (hi : ∀ᶠ N in atTop,
      PathIntegrable (laws (iid m N) (p N)) (fisher (τ N) (U N)) T) :
    SmallDiffusionLoss m p U S τ σ T := by
  rcases h with he | ⟨hσ,C,hC⟩ | ⟨rfl,C,hC⟩
  · refine ⟨fun _ => 0, by simp, ?_⟩
    filter_upwards [he,hn] with N heN hnN
    rw [← heN]
    exact control_equal _ _ _ hnN _
  · refine ⟨_,scaled_loss_tendsto (mismatch_tendsto hσ ht) C,?_⟩
    filter_upwards [hi,hC,ht.eventually (lt_mem_nhds hσ)] with N hiN hCN hpN
    exact control_positive _ hpN hσ hiN hCN
  · have hl : Tendsto (fun N => τ N / 4) atTop (𝓝 0) := by simpa using ht.div_const 4
    refine ⟨_,scaled_loss_tendsto hl C,?_⟩
    filter_upwards [hn,hC] with N hnN hCN
    exact control_vanishing _ hnN hCN.1 hCN.2

variable {X : Type*} [MeasurableSpace X] [MeasurableSpace V] [BorelSpace V]
  [SecondCountableTopology V] [CompleteSpace V] [SigmaFinite m]
  {π : Z → X} {K : X → X → V} {M δ θ : ℝ} {q : ℝ → Z → ℝ}

/-- The three cases of Theorem 2, with the integrals needed in each case
displayed in DiffusionRegime. -/
theorem theorem2_regimes (hK : BoundedForce K M) (hq : Reference m π q S δ θ T)
    (hb : ParticleFamily m π K p q U S τ σ T)
    (hn : ∀ᶠ N in atTop, 0 ≤ τ N) (ht : Tendsto τ atTop (𝓝 σ))
    (hd : DiffusionRegime m p U S τ σ T)
    (h0 : Tendsto (fun N => particleKL m (p N 0) (q 0)) atTop (𝓝 0)) :
    Chaos m p q T :=
  theorem2_balance hK hq hb (hd.small hn ht (hb.mono fun _ h => h.1.diss)) h0

end
end JabinWang.JFA
