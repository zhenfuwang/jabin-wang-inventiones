import JabinWang.InviscidKL

/-!
# Relative entropy from the energy inequality alone

For very small particle diffusivity compared with a positive reference
diffusivity, the energy bound controls the mismatch directly. Subtracting
the initial logarithmic observation keeps the initial relative entropy
with coefficient one.
-/

namespace JabinWang.Inviscid
open MeasureTheory Real Set
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {e : Fin d → E} {F : Cell d → E}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {f D : Cell d → ℝ}
  {r : ℝ → Cell d → ℝ} {τ t s L C : ℝ}

theorem EnergyPath.coarse_real (hp : EnergyPath ρ w f D τ t) (hN : 0 < N)
    (ht : 0 ≤ t) (hτ : 0 ≤ τ) (hr : LogPath r t C)
    (hF : BoundedDivergence F f e) (hm : Measurable D) (hb : ∀ x, |D x| ≤ L) (hz : D 0 = 0)
    (h0 : absoluteKL (jointVolume N d) (ρ 0) ≠ ∞) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t),
      particleEntropy (torusVolume d) (ρ s) (r s) ≤
        particleEntropy (torusVolume d) (ρ 0) (r 0) + (2 * C + s * (divergenceSize f + L)) := by
  have hs₀ := left_mem_Icc.mpr ht
  have he₀ := hr.endpoint hs₀ hp.initial.1 hp.initial.2 h0
  have hb₀ := (abs_le.mp (hr.observation_bound hs₀ hp.initial.1 hp.initial.2)).2
  filter_upwards [hp.endpoints hr h0, hp.dissipation, hp.probability,
    ae_restrict_mem measurableSet_Icc] with s he hd hρ hs
  have ha := hd.real_bound hp.toProbabilityData hs hτ hF hm hb hz h0
  dsimp only at ha
  rw [(absoluteKL_formula hρ.1 hρ.2).2, (absoluteKL_formula hp.initial.1 hp.initial.2).2] at ha
  have hf := mul_nonneg hτ (ENNReal.toReal_nonneg (a := totalFisher ρ w s))
  have hdv := (abs_le.mp (totalDiv_integral hp.toProbabilityData hs hF hm hb hz).2.2).1
  have hlo := (abs_le.mp (hr.observation_bound hs hρ.1 hρ.2)).1
  rw [hr.split hs he, hr.split hs₀ he₀]
  unfold logPairing jointVolume at *
  have hn : 0 < (N : ℝ) := by positivity
  field_simp
  linarith only [ha, hf, hdv, hb₀, hlo]

theorem EnergyPath.coarse (hp : EnergyPath ρ w f D τ t) (hN : 0 < N)
    (ht : 0 ≤ t) (hτ : 0 ≤ τ) (hr : LogPath r t C)
    (hF : BoundedDivergence F f e) (hm : Measurable D) (hb : ∀ x, |D x| ≤ L) (hz : D 0 = 0) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t),
      particleKL (torusVolume d) (ρ s) (r s) ≤ particleKL (torusVolume d) (ρ 0) (r 0) +
        ENNReal.ofReal (2 * C + s * (divergenceSize f + L)) := by
  by_cases hi : particleKL (torusVolume d) (ρ 0) (r 0) = ∞
  · filter_upwards with s
    simp [hi]
  have hs₀ := left_mem_Icc.mpr ht
  have h0 := (particleKL_finite_iff hN hp.initial.1 hp.initial.2
    (hr.pos 0 hs₀) (hr.mass 0 hs₀) hr.measurable.of_uncurry_left (hr.bound 0 hs₀)).mp hi
  have hk₀ := (particleKL_formula hN hp.initial.1 hp.initial.2
    (ae_of_all _ (hr.pos 0 hs₀)) (hr.mass 0 hs₀)).2
  filter_upwards [hp.coarse_real hN ht hτ hr hF hm hb hz h0, hp.probability, hp.endpoints hr h0,
    ae_restrict_mem measurableSet_Icc] with s hs hq he hst
  have hj := particleKL_formula hN hq.1 hq.2 (ae_of_all _ (hr.pos s hst)) (hr.mass s hst)
  rw [← hj.2, ← hk₀] at hs
  have hu := (ENNReal.ofReal_le_ofReal hs).trans ENNReal.ofReal_add_le
  rwa [ENNReal.ofReal_toReal (hj.1.mpr he.integrable_log_ratio), ENNReal.ofReal_toReal hi] at hu

end JabinWang.Inviscid
