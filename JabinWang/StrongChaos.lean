import JabinWang.MarginalError
import JabinWang.EntropyFamily

/-!
# From entropy convergence to strong propagation of chaos

Use the original versions of the densities and the essential supremum
in time. Exchangeability is needed only at almost every time, separately
for each particle count. The bound is simultaneous for all choices of
the observed labels.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {N k d : ℕ} {r v : ℝ → Cell d → ℝ} {t c σ C H S D : ℝ}

def ExchangeableOn (ρ : ℝ → (Fin N → Cell d) → ℝ) (t : ℝ) : Prop :=
  ∀ᵐ s ∂volume.restrict (Icc 0 t), ExchangeableDensity (torusVolume d) (ρ s)

/-- L∞ in time of the largest L¹ error over all selections of k labels. -/
noncomputable def essentialMarginalError (k : ℕ) (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (r : ℝ → Cell d → ℝ) (t : ℝ) : ℝ≥0∞ :=
  essSup (fun s => marginalError (torusVolume d) k (ρ s) (r s)) (volume.restrict (Icc 0 t))

theorem essentialMarginalError_bound {ρ : ℝ → (Fin N → Cell d) → ℝ}
    (hk : 0 < k) (hp : ProbabilityData ρ t) (hv : ReferenceVersion r v t c)
    (he : ExchangeableOn ρ t) :
    essentialMarginalError k ρ r t ≤ (2 * k * essentialKL ρ r t) ^ (1 / 2 : ℝ) := by
  apply essSup_le_of_ae_le
  filter_upwards [ae_restrict_mem measurableSet_Icc, he, hp.probability, hv.agree,
    ENNReal.ae_le_essSup (μ := volume.restrict (Icc 0 t))
      (fun s => particleKL (torusVolume d) (ρ s) (r s))] with s hs he' hp' hv' hu
  have hr : r s =ᵐ[torusVolume d] v s := ae_restrict_of_ae hv'.symm
  have hm : Measurable (ρ s) := hp.measurable.comp (measurable_const.prodMk measurable_id)
  have hh : particleKL (torusVolume d) (ρ s) (v s) ≤ essentialKL ρ r t :=
    (particleKL_congr (ae_eq_refl _) hr).ge.trans hu
  change marginalError _ k (ρ s) (r s) ≤ _
  rw [marginalError_congr k (ae_eq_refl _) hr]
  refine (he'.marginalError_le hk hp'.1 hp'.2 hm (hv.pos hs) (hv.measurable hs)
    (hv.density s hs).2).trans ?_
  exact ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left hh (by positivity)) (by norm_num)

theorem marginalError_rate_constant (k N : ℕ) (hC : 0 ≤ C) :
    ((2 : ℝ≥0∞) * k * ENNReal.ofReal (C / N)) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (Real.sqrt (2 * k * C) / Real.sqrt N) := by
  have ha : 0 ≤ (2 : ℝ) * k * C := by positivity
  have hb : (2 : ℝ≥0∞) * k * ENNReal.ofReal (C / N) =
      ENNReal.ofReal (2 * k * C / N) := by
    rw [mul_div_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
    simp
  rw [hb, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
    Real.sqrt_div ha]

namespace EntropyFamily

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {τ : ℕ → ℝ}

theorem marginal_bound (h : EntropyFamily ρ q r v e F f κ t σ c τ)
    (hk : 0 < k) (hn : 0 < N) (he : ExchangeableOn (ρ N) t) :
    essentialMarginalError k (ρ N) r t ≤ (2 * k * essentialKL (ρ N) r t) ^ (1 / 2 : ℝ) := by
  obtain ⟨_, hw, _⟩ := h.solution N hn
  exact essentialMarginalError_bound hk hw.toProbabilityData h.toReferenceVersion he

theorem marginal_tendsto (h : EntropyFamily ρ q r v e F f κ t σ c τ)
    (hk : 0 < k) (he : ∀ N, 0 < N → ExchangeableOn (ρ N) t)
    (hu : Tendsto (fun N => essentialKL (ρ N) r t) atTop (𝓝 0)) :
    Tendsto (fun N => essentialMarginalError k (ρ N) r t) atTop (𝓝 0) := by
  have hb := ENNReal.Tendsto.const_mul (a := 2 * k) hu
    (Or.inr (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top _)))
  have hs := hb.ennrpow_const (1 / 2 : ℝ)
  rw [mul_zero, ENNReal.zero_rpow_of_pos (by norm_num)] at hs
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (Eventually.of_forall fun _ => zero_le _)
    ((eventually_gt_atTop 0).mono fun N hn => h.marginal_bound hk hn (he N hn))

theorem marginal_rate (h : EntropyFamily ρ q r v e F f κ t σ c τ)
    (hk : 0 < k) (hn : 0 < N) (he : ExchangeableOn (ρ N) t)
    (hC : 0 ≤ C) (hu : essentialKL (ρ N) r t ≤ ENNReal.ofReal (C / N)) :
    essentialMarginalError k (ρ N) r t ≤
      ENNReal.ofReal (Real.sqrt (2 * k * C) / Real.sqrt N) :=
  (h.marginal_bound hk hn he).trans ((ENNReal.rpow_le_rpow
    (mul_le_mul_of_nonneg_left hu (by positivity)) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq
      (marginalError_rate_constant k N hC))

end EntropyFamily
end JabinWang
