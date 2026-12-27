import JabinWang.InviscidInteraction
import JabinWang.InviscidTime

/-!
# Combining the logarithmic test with the entropy dissipation

The lower bound on the logarithmic observation has the opposite
divergence and Fisher contributions to those from (8). Subtracting
it gives (43). The shifted time comparison retains the extra term
1/N on the left.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set Real
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {f D : Cell d → ℝ}
  {K : Fin d → Cell d → ℝ} {g : ℝ → Fin d → Cell d → ℝ}
  {A L B C G σ τ t s : ℝ}

/-- The one-sided test estimate before invoking entropy dissipation. -/
def LogBalance (ρ : ℝ → (Fin N → Cell d) → ℝ) (r : ℝ → Cell d → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (f : Cell d → ℝ)
    (K : Fin d → Cell d → ℝ) (D : Cell d → ℝ) (g : ℝ → Fin d → Cell d → ℝ)
    (σ τ G t : ℝ) : Prop :=
  ∀ᵐ s ∂volume.restrict (Icc 0 t),
    let ν := particleLaw (jointVolume N d) ρ s
    (∫ z, interaction K D r g z ∂ν) ≤
      observation ρ (logarithm r) s - observation ρ (logarithm r) 0 +
      (∫ z, totalDiv f D z ∂ν) + τ * (totalFisher ρ w s).toReal +
      N * (mismatch σ τ * G ^ 2 * s)

variable [InnerProductSpace ℝ E] {e : Fin d → E} {F : Cell d → E}

theorem LogBalance.equation43 (h : LogBalance ρ r w f K D g σ τ G t)
    (hN : 0 < N) (ht : 0 ≤ t) (hτ : 0 ≤ τ)
    (hp : EnergyPath ρ w f D τ t) (hr : LogPath r t C)
    (hF : BoundedDivergence F f e) (hk : IntegrableKernel K D)
    (hb : ∀ x, |D x| ≤ L) (hz : D 0 = 0)
    (h0 : absoluteKL (jointVolume N d) (ρ 0) ≠ ∞)
    (hi : Integrable (interaction K D r g) (particleLaw (jointVolume N d) ρ t)) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t),
      particleEntropy (torusVolume d) (ρ s) (r s) ≤
        particleEntropy (torusVolume d) (ρ 0) (r 0) + mismatch σ τ * G ^ 2 * s -
        ∫ q in (0 : ℝ)..s, pairRate ρ K D r g q := by
  have he0 := hr.endpoint (left_mem_Icc.mpr ht) hp.initial.1 hp.initial.2 h0
  filter_upwards [h, hp.endpoints hr h0, hp.dissipation, hp.probability,
    ae_restrict_mem measurableSet_Icc] with s hh he hd hρ hs
  have ha := hd.real_bound hp.toProbabilityData hs hτ hF hk.divergence.measurable hb hz h0
  dsimp only at hh ha
  rw [(absoluteKL_formula hρ.1 hρ.2).2, (absoluteKL_formula hp.initial.1 hp.initial.2).2] at ha
  rw [hr.split hs he, hr.split (left_mem_Icc.mpr ht) he0,
    ← (pairRate_integral hp.toProbabilityData hs hi).1]
  unfold logPairing jointVolume at *
  have hn : 0 < (N : ℝ) := by positivity
  field_simp
  linarith only [ha, hh]

theorem LogBalance.estimate (h : LogBalance ρ r w f K D g σ τ G t)
    (hN : 0 < N) (ht : 0 < t) (hτ : 0 ≤ τ)
    (hp : EnergyPath ρ w f D τ t) (hr : LogPath r t C)
    (hF : BoundedDivergence F f e) (hk : IntegrableKernel K D)
    (hg : MomentPath K D r g A L B t) (hz : D 0 = 0)
    (h0 : absoluteKL (jointVolume N d) (ρ 0) ≠ ∞) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t),
      particleEntropy (torusVolume d) (ρ s) (r s) + 1 / N ≤
        upper N (particleEntropy (torusVolume d) (ρ 0) (r 0)) (coefficient d B) (A + L) σ τ G s := by
  obtain ⟨q, hq, hqt⟩ := (Measure.dense_of_ae (ae_imp_of_ae_restrict
    hg.slices)).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr ht)
  have hv := (hq (Ioo_subset_Icc_self hqt)).2
  have hH := hp.entropy ht.le hτ hF hk.divergence.measurable hv.bound hz hr h0
  obtain ⟨hi, hle⟩ := hg.estimate hk hr.measurable hN ht.le hp.toProbabilityData
    (hp.endpoints hr h0) hH
  have hb := h.equation43 hN ht.le hτ hp hr hF hk hv.bound hz h0 hi
  exact comparison ht.le hτ (coefficient_pos _ hv.growth).le
    (add_nonneg hv.velocity hv.divergence) hH
    (pairRate_integral hp.toProbabilityData (right_mem_Icc.mpr ht.le) hi).2 hb hle

end JabinWang.Inviscid
