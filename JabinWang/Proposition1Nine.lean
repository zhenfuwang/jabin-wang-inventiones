import JabinWang.ParticleSelection

/-!
# The entropy and Fisher estimates of Proposition 1

Starting from Definition 2 and finite initial entropy, select a
representative for which (8) and (9) hold simultaneously at every
time. Existence of an entropy solution is a separate assertion.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {d N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {t s σ σN : ℝ}

theorem ParticleVersion.initial_absolute (h : ParticleVersion ρ q t) :
    absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) =
      absoluteKL (Measure.pi fun _ => torusVolume d) (q 0) :=
  densityKL_congr h.initial (ae_eq_refl _)

/-- The Fisher contribution on the right of (10), before adding 1 + s. -/
noncomputable def fisherBudget (N : ℕ) (S₀ : ℝ) (κ : KernelDistribution d)
    (f : Cell d → ℝ) (σ s : ℝ) : ℝ :=
  2 / (N * σ) * S₀ + s * frobeniusNegativeNorm (kernelDiv κ) ^ 2 / σ ^ 2 +
    s * (2 * divergenceSize f / σ)

/-- The score bound uses the endpoint dissipation, independently of the
transport equation used to obtain it. -/
theorem ParticleTestingData.score_bound (h : ParticleTestingData ρ w e F t)
    (hN : 0 < N) (hσ : 0 < σ) (hle : σ ≤ σN) (he : Orthonormal ℝ e)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hs : s ∈ Icc 0 t) (hu : DissipationAt ρ w e f κ σN s) :
    let m := Measure.pi (fun _ : Fin N => torusVolume d)
    scoreEnergy (particleLaw m ρ s) (densityScore ρ w) / N ≤
      fisherBudget N (logPairing m (ρ 0) (ρ 0)) κ f σ s := by
  intro m
  let I := scoreEnergy (particleLaw m ρ s) (densityScore ρ w)
  let S := logPairing m (ρ 0) (ρ 0)
  have hb := h.production hs hσ hle he hk hd hF hu.fisher hu.dissipation
  have hz : 0 ≤ logPairing m (ρ s) (ρ s) :=
    ENNReal.toReal_nonneg.trans_eq (absoluteKL_formula (ae_of_all _ (h.nonneg s)) (h.mass s hs)).2
  have hi : 0 ≤ I := scoreEnergy_nonneg _ _
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hi' : σ / 2 * I ≤ S + N * s * productionRate κ f σ := by
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle (by norm_num)) hi).trans
      ((le_add_of_nonneg_left hz).trans hb)
  apply (mul_le_mul_iff_right₀ (show 0 < (N : ℝ) * (σ / 2) by positivity)).mp
  calc
    _ = σ / 2 * I := by change (N : ℝ) * (σ / 2) * (I / N) = _; field_simp
    _ ≤ _ := hi'
    _ = _ := by unfold fisherBudget productionRate S; field_simp; ring

theorem ClosedEntropySolution.score_bound (h : ClosedEntropySolution ρ w e F f κ σN t)
    (hN : 0 < N) (hσ : 0 < σ) (hle : σ ≤ σN) (he : Orthonormal ℝ e)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞) (hs : s ∈ Icc 0 t) :
    let m := Measure.pi (fun _ : Fin N => torusVolume d)
    scoreEnergy (particleLaw m ρ s) (densityScore ρ w) / N ≤
      fisherBudget N (logPairing m (ρ 0) (ρ 0)) κ f σ s :=
  (h.testing (hσ.trans_le hle) he h0 h.nonneg h.mass).score_bound hN hσ hle he hk hd hF hs
    (h.finiteAt h0 s hs)

/-- Formula (9) with the original initial density on the right. All
displayed real integrals are finite by the accompanying data. -/
theorem proposition1_nine (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hle : σ ≤ σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (h : EntropySolution ρ e F f κ σN t) :
    let m := Measure.pi (fun _ : Fin N => torusVolume d)
    Integrable (fun x => ρ 0 x * Real.log (ρ 0 x)) m ∧
    ∃ q w, ParticleVersion ρ q t ∧ CompactEntropySolution ρ w e F f κ σN t ∧
      ClosedEntropySolution q w e F f κ σN t ∧
      (∀ᵐ s ∂volume.restrict (Icc 0 t), EntropyFisherBound ρ w κ f σ σN s) ∧
      ∀ s ∈ Icc 0 t, DissipationAt q w e f κ σN s ∧
        (∫ x, q s x * Real.log (q s x) ∂m) +
          σN / 2 * (∑ i, ∫ z, ‖w i z‖ ^ 2 / q z.1 z.2 ∂(volume.restrict (Ioc 0 s)).prod m) ≤
        (∫ x, ρ 0 x * Real.log (ρ 0 x) ∂m) +
          N * s * frobeniusNegativeNorm (kernelDiv κ) ^ 2 / (2 * σ) +
          N * s * divergenceSize f := by
  intro m
  obtain ⟨w, hw⟩ := h
  have hi := absoluteKL_formula hw.initial.1 hw.initial.2
  obtain ⟨q, hv, hq, _⟩ := hw.selection hN ht (hσ.trans_le hle) e hk hd hF h0
  refine ⟨hi.1.mp h0, q, w, hv, hw, hq, hw.energy hσ hle e.orthonormal hk hd hF, ?_⟩
  intro s hs
  have hq0 := hv.initial_absolute.symm.trans_ne h0
  have hu := hq.finiteAt hq0 s hs
  have hp := hq.testing (hσ.trans_le hle) e.orthonormal hq0 hq.nonneg hq.mass
  have hb := hp.production hs hσ hle e.orthonormal hk hd hF hu.fisher hu.dissipation
  dsimp only at hb
  rw [scoreEnergy_densityScore hq.measurable hq.nonneg] at hb
  have he : logPairing m (q 0) (q 0) = logPairing m (ρ 0) (ρ 0) :=
    (absoluteKL_formula hq.initial.1 hq.initial.2).2.symm.trans
      ((congrArg ENNReal.toReal hv.initial_absolute.symm).trans hi.2)
  refine ⟨hu, hb.trans_eq ?_⟩
  rw [he, productionRate, mul_add, ← mul_div_assoc, ← add_assoc]
  rfl

end JabinWang
