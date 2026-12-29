import JabinWang.JFA.BoundedComparison

/-!
# Closed-interval limits after removing the regularization
-/

namespace JabinWang.JFA

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

variable {Z V : Type*} [MeasurableSpace Z] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {m : Measure Z} {p : ∀ N : ℕ, ℝ → (Fin N → Z) → ℝ}
  {U : ∀ N : ℕ, ℝ → (Fin N → Z) → Fin N → V} {S : ℝ → Z → V}
  {τ : ℕ → ℝ} {σ T : ℝ}

theorem DiffusionRegime.loss (h : DiffusionRegime m p U S τ σ T)
    (hp : ∀ᶠ N in atTop, Dissipates (iid m N) (p N) (U N) (τ N) T)
    (ht : Tendsto τ atTop (𝓝 σ)) :
    ∃ D : ℕ → ℝ, Tendsto (fun N => D N / (N : ℝ)) atTop (𝓝 0) ∧
      ∀ᶠ N in atTop, LossBound (laws (iid m N) (p N)) (U N) (tensorScore N S)
        (τ N) σ T (D N) := by
  rcases h with he | ⟨hσ,C,hC⟩ | ⟨rfl,C,hC⟩
  · refine ⟨fun _ => 0, by simp, ?_⟩
    filter_upwards [he,hp] with N heN hpN
    rw [← heN]
    exact LossBound.equal hpN.nonneg _ _ _ _
  · refine ⟨_,scaled_loss_tendsto (mismatch_tendsto hσ ht) |C|,?_⟩
    filter_upwards [hp,hC,ht.eventually (lt_mem_nhds hσ)] with N hpN hCN htN
    exact LossBound.positive _ htN hσ hpN.fisher (by positivity)
      (hCN.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)))
  · have hl : Tendsto (fun N => τ N / 4) atTop (𝓝 0) := by simpa using ht.div_const 4
    refine ⟨_,scaled_loss_tendsto hl |C|,?_⟩
    filter_upwards [hp,hC] with N hpN hCN
    exact LossBound.vanishing _ hpN.nonneg hCN.1 (by positivity)
      (hCN.2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)))

variable {X : Type*} [MeasurableSpace X] [MeasurableSpace V] [BorelSpace V]
  [SecondCountableTopology V] [CompleteSpace V] [SigmaFinite m]
  {π : Z → X} {K : X → X → V} {B M δ θ : ℝ} {q : ℝ → Z → ℝ}

/-- Theorem 2 with bounded logarithmic tests, trace entropy inequalities
and the integrals specific to the three diffusion regimes. -/
theorem chaos_logTests (hK : BoundedForce K M) (hz : ∀ a, K a a = 0)
    (hq : Reference m π q S δ θ T) (hb : ∀ s ∈ Icc 0 T, ∀ z, q s z ≤ B)
    (hp : ∀ᶠ N in atTop, Dissipates (iid m N) (p N) (U N) (τ N) T)
    (he : ∀ᶠ N in atTop, ∀ t ∈ Icc 0 T, DissipatesAt (iid m N) (p N) (U N) (τ N) t)
    (hw : ∀ᶠ N in atTop, TailControl (iid m N) m (fun z i => z i) (p N) T)
    (h : ∀ᶠ N in atTop, LiouvilleTests m π K (p N) q (U N) S (τ N) σ T)
    (ht : Tendsto τ atTop (𝓝 σ)) (hd : DiffusionRegime m p U S τ σ T)
    (h0 : Tendsto (fun N => particleKL m (p N 0) (q 0)) atTop (𝓝 0)) :
    Chaos m p q T := by
  obtain ⟨D,hD,hc⟩ := hd.loss hp ht
  have hr := rate_nonneg hK.nonneg hq.positive hq.one_le
  refine chaos_of_estimate (Real.exp (rate M δ θ * T)) hq.density h0 hD ?_
  filter_upwards [eventually_gt_atTop 0,hp,he,hw,h,hc,
    h0.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with N hn hpN heN hwN hN hcN hfin
  intro t htt
  obtain ⟨hpair,hf,hle⟩ := theorem2_logTests hn hK hz hq hb hpN hwN hN hcN hfin.ne htt (heN t htt)
  refine ⟨hpair.dominated,hf,?_⟩
  refine (le_add_of_nonneg_right (by positivity)).trans (hle.trans ?_)
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left htt.2 hr))
    (add_nonneg (add_nonneg ENNReal.toReal_nonneg (div_nonneg hcN.nonneg
      (Nat.cast_nonneg _))) (by positivity))

end
end JabinWang.JFA
