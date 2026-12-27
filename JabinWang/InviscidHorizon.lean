import JabinWang.InviscidCoarse

/-!
# A finite-horizon version of (16)

The exponent and the linear error use a common constant. A uniform
constant for arbitrarily long intervals would fail even for the
heat equation with zero drift. The sharper quadratic estimate applies
on the full range of positive particle diffusivities independently.
-/

namespace JabinWang.Inviscid
open MeasureTheory Real Set
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {e : Fin d → E} {F : Cell d → E}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {f D : Cell d → ℝ}
  {r : ℝ → Cell d → ℝ} {σ τ t s A L R M C G U : ℝ}

/-- The right hand side of (16) with a specified comparison constant. -/
def LinearEstimate (ρ : ℝ → (Fin N → Cell d) → ℝ) (r : ℝ → Cell d → ℝ)
    (M R σ τ t : ℝ) : Prop :=
  let H q := particleKL (torusVolume d) (ρ q) (r q)
  ∀ᵐ s ∂volume.restrict (Icc 0 t),
    H s ≤ ENNReal.ofReal (exp (M * R * s)) *
      (H 0 + 1 / N + ENNReal.ofReal (M * (1 + R * s) * |σ - τ|))

theorem Estimate.linear (h : Estimate ρ r M R σ τ G t)
    (hM : 0 ≤ M) (hR : 0 ≤ R) (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hle : σ ≤ 2 * τ)
    (hu : M + G ^ 2 * t / 4 ≤ U) : LinearEstimate ρ r U R σ τ t := by
  unfold LinearEstimate
  dsimp only
  filter_upwards [h, ae_restrict_mem measurableSet_Icc] with s hs hst
  have hs' := hst.1
  have ht := hs'.trans hst.2
  have hmu := (le_add_of_nonneg_right (a := M) (by positivity)).trans hu
  have hu' := hM.trans hmu
  have hl : G ^ 2 * t / 4 ≤ U * (1 + R * s) :=
    ((le_add_of_nonneg_left hM).trans hu).trans (le_mul_of_one_le_right hu'
      (le_add_of_nonneg_right (mul_nonneg hR hs')))
  refine (le_add_right le_rfl).trans (hs.trans (mul_le_mul' ?_ (add_le_add_left ?_ _)))
  · exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by gcongr))
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right (mismatch_le hσ hτ hle) (sq_nonneg G))
    hst.2 hs' (by positivity)) ?_
  linarith only [mul_le_mul_of_nonneg_right hl (abs_nonneg (σ - τ))]

theorem Estimate.equal (h : Estimate ρ r M R σ σ G t) :
    LinearEstimate ρ r M R σ σ t := by
  unfold LinearEstimate
  dsimp only
  filter_upwards [h] with s hs
  apply le_trans (le_add_right (c := 1 / (N : ℝ≥0∞)) le_rfl)
  simpa [mismatch] using hs

noncomputable def horizonConstant (M G C V σ t : ℝ) :=
  M + G ^ 2 * t / 4 + 2 * (2 * C + t * V + 1) / σ

private theorem coarse_error (hτ : 0 ≤ τ) (hle : 2 * τ < σ) (hC : 0 ≤ C)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hM : 0 ≤ M) (hs : s ∈ Icc 0 t) {V : ℝ} (hV : 0 ≤ V) :
    2 * C + s * (V + L) ≤ horizonConstant M G C V σ t * (1 + (A + L) * s) * |σ - τ| := by
  have hs' := hs.1
  have ht := hs'.trans hs.2
  have hσ : 0 < σ := by linarith
  let Q := 2 * C + t * V + 1
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hq : Q ≤ horizonConstant M G C V σ t * |σ - τ| := by
    calc
      _ = (2 * Q / σ) * (σ / 2) := by field_simp
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_left (by positivity)) (by
        rw [abs_of_pos (by linarith : 0 < σ - τ)]
        linarith) (by positivity) (by positivity)
  rw [mul_right_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hq (by positivity))
  have h1 : 1 ≤ Q := by unfold Q; linarith [mul_nonneg ht hV]
  have h2 : 2 * C + s * V ≤ Q := by
    unfold Q
    linarith [mul_le_mul_of_nonneg_right hs.2 hV]
  linarith only [h2, mul_le_mul_of_nonneg_right h1 (show 0 ≤ (A + L) * s by positivity),
    mul_nonneg hA hs']

theorem EnergyPath.linear (hp : EnergyPath ρ w f D τ t)
    (hN : 0 < N) (ht : 0 ≤ t) (hσ : 0 ≤ σ) (hτ : 0 ≤ τ)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hM : 0 ≤ M) (hr : LogPath r t C)
    (hF : BoundedDivergence F f e) (hm : Measurable D) (hb : ∀ x, |D x| ≤ L) (hz : D 0 = 0)
    (h : σ ≤ 2 * τ → Estimate ρ r M (A + L) σ τ G t) :
    LinearEstimate ρ r (horizonConstant M G C (divergenceSize f) σ t) (A + L) σ τ t := by
  have hC := (abs_nonneg _).trans (hr.bound 0 (left_mem_Icc.mpr ht) 0)
  have hV : 0 ≤ divergenceSize f := ENNReal.toReal_nonneg
  rcases le_or_gt σ (2 * τ) with hle|hle
  · exact (h hle).linear hM (add_nonneg hA hL) hσ hτ hle (le_add_of_nonneg_right (by positivity))
  unfold LinearEstimate
  dsimp only
  filter_upwards [hp.coarse hN ht hτ hr hF hm hb hz, ae_restrict_mem measurableSet_Icc]
    with s hs hst
  have hs' := hst.1
  refine hs.trans (le_trans (add_le_add (le_add_right (c := 1 / (N : ℝ≥0∞)) le_rfl) (ENNReal.ofReal_le_ofReal
    (coarse_error (G := G) hτ hle hC hA hL hM hst hV))) ?_)
  apply le_mul_of_one_le_left bot_le
  exact ENNReal.one_le_ofReal.mpr (one_le_exp_iff.mpr (by unfold horizonConstant; positivity))

end JabinWang.Inviscid
