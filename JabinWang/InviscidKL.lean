import JabinWang.InviscidLogBalance

/-!
# Extended entropy after the logarithmic test

The initial relative entropy may be infinite. The finite branch
gives an estimate for the original particle law at almost every
time. The mismatch term is quadratic before any comparison with the
linear rate in (16).
-/

namespace JabinWang.Inviscid
open MeasureTheory Real Set
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {e : Fin d → E} {F : Cell d → E}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {f D : Cell d → ℝ}
  {K : Fin d → Cell d → ℝ} {r : ℝ → Cell d → ℝ} {g : ℝ → Fin d → Cell d → ℝ}
  {σ τ t s G A L B C : ℝ}

def Estimate (ρ : ℝ → (Fin N → Cell d) → ℝ) (r : ℝ → Cell d → ℝ)
    (M R σ τ G t : ℝ) : Prop :=
  let H q := particleKL (torusVolume d) (ρ q) (r q)
  ∀ᵐ s ∂volume.restrict (Icc 0 t),
    H s + 1 / N ≤ ENNReal.ofReal (exp (M * R * s)) *
      (H 0 + 1 / N + ENNReal.ofReal (mismatch σ τ * G ^ 2 * s))

theorem estimate_of_log_test (hN : 0 < N) (ht : 0 < t) (hτ : 0 ≤ τ) (hσ : τ = 0 → σ = 0)
    (hp : EnergyPath ρ w f D τ t) (hr : LogPath r t C)
    (hF : BoundedDivergence F f e) (hk : IntegrableKernel K D)
    (hg : MomentPath K D r g A L B t) (hz : D 0 = 0)
    (hG : σ ≠ τ → ScoreBound e g G t)
    (ha : absoluteKL (jointVolume N d) (ρ 0) ≠ ∞ →
      Admissible ρ w e F f K D σ τ t (referenceFields e F f K D σ r g)) :
    Estimate ρ r (coefficient d B) (A + L) σ τ G t := by
  unfold Estimate
  dsimp only
  by_cases hi : particleKL (torusVolume d) (ρ 0) (r 0) = ∞
  · filter_upwards with s
    rw [hi, top_add, top_add, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (exp_pos _)).ne']
    exact le_top
  have hs₀ := left_mem_Icc.mpr ht.le
  have h0 := (particleKL_finite_iff hN hp.initial.1 hp.initial.2
    (hr.pos 0 hs₀) (hr.mass 0 hs₀) hr.measurable.of_uncurry_left (hr.bound 0 hs₀)).mp hi
  have hb := (ha h0).log_balance hp.toProbabilityData hτ hσ hg.measurable hG
  have hh := hb.estimate hN ht hτ hp hr hF hk hg hz h0
  have hk₀ := (particleKL_formula hN hp.initial.1 hp.initial.2
    (ae_of_all _ (hr.pos 0 hs₀)) (hr.mass 0 hs₀)).2
  have h₀ : 0 ≤ particleEntropy (torusVolume d) (ρ 0) (r 0) := ENNReal.toReal_nonneg.trans_eq hk₀
  filter_upwards [hh, hp.probability, hp.endpoints hr h0, ae_restrict_mem measurableSet_Icc]
    with s hs hq he hst
  have hj := particleKL_formula hN hq.1 hq.2 (ae_of_all _ (hr.pos s hst)) (hr.mass s hst)
  have hl : 0 ≤ particleEntropy (torusVolume d) (ρ s) (r s) := ENNReal.toReal_nonneg.trans_eq hj.2
  have hn : 0 < (N : ℝ) := by positivity
  have hm := mul_nonneg (mul_nonneg (mismatch_nonneg σ hτ) (sq_nonneg G)) hst.1
  have hv := ENNReal.ofReal_le_ofReal hs
  unfold upper at hv
  rw [ENNReal.ofReal_add hl (by positivity), ENNReal.ofReal_mul (exp_pos _).le,
    ENNReal.ofReal_add (by positivity) hm, ENNReal.ofReal_add h₀ (by positivity),
    ← hj.2, ← hk₀, ENNReal.ofReal_toReal hi,
    ENNReal.ofReal_toReal (hj.1.mpr he.integrable_log_ratio), ENNReal.ofReal_div_of_pos hn,
    ENNReal.ofReal_one, ENNReal.ofReal_natCast] at hv
  exact hv

end JabinWang.Inviscid
