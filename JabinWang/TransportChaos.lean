import JabinWang.TransportTrace
import JabinWang.ClosedChaos

/-!
# Uniform convergence in transport distance

Transfer the strong marginal estimates to the quotient laws. The same
choice of representatives works for all p, all orders, and all labels.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {d N k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {p t σ c C : ℝ} {τ : ℕ → ℝ}

theorem tendsto_transportBound {ι : Type*} {l : Filter ι} {δ : ι → ℝ≥0∞}
    (hp : 0 < p) (h : Tendsto δ l (𝓝 0)) :
    Tendsto (fun i => transportBound p (δ i)) l (𝓝 0) := by
  have he := ENNReal.Tendsto.div_const (b := 2) h (Or.inr (by norm_num))
  have ha := ENNReal.Tendsto.const_mul (a := 1 / 2) (he.ennrpow_const (1 / p))
    (Or.inr (by norm_num))
  change Tendsto _ _ (𝓝 (transportBound p 0)) at ha
  rw [transportBound_zero hp] at ha
  exact ha

namespace SelectedFamily

variable {Regular : (ℝ → Cell d → ℝ) → Prop}
    (h : SelectedFamily ρ q r v e F f κ t σ c τ Regular)
include h

theorem transport_limit {m : ℕ → ℕ} (hp : 0 < p)
    (hm : Tendsto (fun N => intervalMarginalError (m N) (q N) v t) atTop (𝓝 0)) :
    Tendsto (fun N => intervalTransport p (m N) (q N) v t) atTop (𝓝 0) ∧
    Tendsto (fun N => essentialTransport p (m N) (ρ N) r t) atTop (𝓝 0) := by
  have ht : Tendsto (fun N => intervalTransport p (m N) (q N) v t) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_transportBound hp hm) (Eventually.of_forall fun _ => zero_le _) ?_
    filter_upwards [eventually_gt_atTop 0] with N hn
    exact (h.law N hn).intervalTransport_le h.toReferenceVersion hp (m N)
  refine ⟨ht, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => zero_le _) ?_⟩
  filter_upwards [eventually_gt_atTop 0] with N hn
  exact essentialTransport_le_interval p (m N) (h.law N hn).toParticleVersion h.toReferenceVersion

theorem transport_bound (hn : 0 < N) (h0 : particleKL (torusVolume d) (ρ N 0) (r 0) ≠ ∞)
    (he : ExchangeableOn (ρ N) t) (hp : 0 < p) (hk : 0 < k) :
    intervalTransport p k (q N) v t ≤ 1 / 2 * (k * intervalKL (q N) v t / 2) ^ (1 / (2 * p)) := by
  have ha := (h.law N hn).traces h0
  refine iSup₂_le fun s hs => ?_
  have hu : particleKL (torusVolume d) (q N s) (v s) ≤ intervalKL (q N) v t :=
    le_iSup₂_of_le s hs le_rfl
  refine ((h.exchangeable hn h0 he hs).marginalTransport_le hp hk (ae_of_all _ (ha.nonneg s))
    (ha.mass s hs) ha.measurable.of_uncurry_left (h.pos hs) (h.measurable hs)
    (h.density s hs).2).trans ?_
  exact mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow
    (ENNReal.div_le_div_right (mul_le_mul_of_nonneg_left hu (by positivity)) _) (by positivity))
    (by positivity)

theorem transport_rate (hn : 0 < N) (h0 : particleKL (torusVolume d) (ρ N 0) (r 0) ≠ ∞)
    (he : ExchangeableOn (ρ N) t) (hp : 0 < p) (hk : 0 < k)
    (hu : intervalKL (q N) v t ≤ ENNReal.ofReal (C / N)) :
    intervalTransport p k (q N) v t = essentialTransport p k (ρ N) r t ∧
    intervalTransport p k (q N) v t ≤ 1 / 2 * ENNReal.ofReal (k * C / (2 * N)) ^ (1 / (2 * p)) := by
  refine ⟨(h.law N hn).transport_eq h.toReferenceVersion h0 hp k,
    (h.transport_bound hn h0 he hp hk).trans ?_⟩
  have heq : k * ENNReal.ofReal (C / N) / 2 = ENNReal.ofReal (k * C / (2 * N)) := by
    rw [show (k : ℝ) * C / (2 * N) = k * (C / N) / 2 by ring,
      ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_mul (Nat.cast_nonneg k)]
    norm_num
  rw [← heq]
  exact mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow
    (ENNReal.div_le_div_right (mul_le_mul_of_nonneg_left hu (by positivity)) _) (by positivity))
    (by positivity)

end SelectedFamily
end JabinWang
