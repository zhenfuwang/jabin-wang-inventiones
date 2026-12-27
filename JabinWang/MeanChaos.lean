import JabinWang.MeanTime

/-!
# Corollary 1 under uniform sampling without replacement
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {N d : ℕ} {T σ σN c θ : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d} {r v : ℝ → Cell d → ℝ}
  {τ : ℕ → ℝ} {p : ∀ N : ℕ, (Fin N → Cell d) → ℝ}
  {e : Fin d → E} {ρ : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ}
  {q : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ}
  {k : ℕ} {m : ℕ → ℕ} {C : ℝ}

/-- With no symmetry assumption, Corollary 1 controls a uniformly
sampled ordered marginal, in root mean square over the labels. -/
theorem SelectedFamily.rms_tendsto {Regular : (ℝ → Cell d → ℝ) → Prop}
    (h : SelectedFamily ρ q r v e F f κ T σ c τ Regular)
    (hlim : Tendsto τ atTop (𝓝 σ))
    (h0 : Tendsto (fun N => particleKL (torusVolume d) (ρ N 0) (r 0)) atTop (𝓝 0))
    (hk : 0 < k) :
    Tendsto (fun N => intervalRMSError k (q N) v T) atTop (𝓝 0) ∧
    Tendsto (fun N => essentialRMSError k (ρ N) r T) atTop (𝓝 0) := by
  have hu := ENNReal.Tendsto.const_mul (a := k) (h.tendsto hlim h0).1
    (Or.inr (ENNReal.natCast_ne_top _))
  rw [mul_zero] at hu
  have hl : Tendsto (fun N => intervalRMSError k (q N) v T) atTop (𝓝 0) := by
    refine tendsto_of_weighted_KL (m := fun _ => k) hu ?_
    filter_upwards [eventually_ge_atTop k] with N hn using h.rms_bound hk hn
  refine ⟨hl,hl.congr' ?_⟩
  filter_upwards [eventually_ge_atTop k,h0.eventually (gt_mem_nhds ENNReal.zero_lt_top)]
    with N hn hi using h.rms_eq (hk.trans_le hn) hn hi.ne

theorem corollary1_mean (hT : 0 < T) (hσ : 0 < σ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e)
    (hr : TorusReference r T c) (heq : CompactFluxEquation κ F r e σ T)
    (hτ : ∀ N, 0 < N → 0 < τ N)
    (hsol : ∀ N, 0 < N → EntropySolution (ρ N) e F f κ (τ N) T)
    (hlim : Tendsto τ atTop (𝓝 σ))
    (h0 : Tendsto (fun N => particleKL (torusVolume d) (ρ N 0) (r 0)) atTop (𝓝 0)) :
    ∃ v q, SelectedFamily ρ q r v e F f κ T σ c τ ∧
      ∀ k, 0 < k → Tendsto (fun N => intervalRMSError k (q N) v T) atTop (𝓝 0) ∧
        Tendsto (fun N => essentialRMSError k (ρ N) r T) atTop (𝓝 0) := by
  obtain ⟨v,q,h⟩ := theorem1_family hT hσ hc e hk hd hF hr heq hτ hsol
  exact ⟨v,q,h,fun _ => h.rms_tendsto hlim h0⟩

/-- For constructed solutions the same result holds at growing marginal
orders controlled by the three weighted errors. -/
theorem InitialFamily.rms_growing {Regular : (ℝ → Cell d → ℝ) → Prop}
    (h : InitialFamily p ρ r v e F f κ T σ c τ Regular)
    (hτ : Tendsto τ atTop (𝓝 σ)) (hp : ∀ᶠ N in atTop, 0 < m N)
    (hm : Tendsto (fun N => (m N : ℝ) / N) atTop (𝓝 0))
    (hi : Tendsto (fun N => m N * (particleKL (torusVolume d) (p N) (r 0)).toReal) atTop (𝓝 0))
    (hdiff : Tendsto (fun N => m N * (σ - τ N) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun N => intervalRMSError (m N) (ρ N) v T) atTop (𝓝 0) := by
  refine tendsto_of_weighted_KL (h.weighted hτ hm hi hdiff) ?_
  filter_upwards [eventually_gt_atTop 0,hp,hm.eventually (gt_mem_nhds zero_lt_one)]
    with N hn hk hlt
  have he := (div_lt_one (Nat.cast_pos.mpr hn : (0 : ℝ) < N)).mp hlt
  exact h.rms_bound hk (Nat.cast_le.mp he.le)

end JabinWang
