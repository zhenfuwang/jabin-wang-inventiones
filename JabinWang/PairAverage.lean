import JabinWang.PairProduct
import JabinWang.Proposition1Nine
import JabinWang.LabelProjection

/-!
# Averaging (10) without symmetry

Take any collection of ordered pairs in which each particle appears
once as the first label. The mean of the lengths of their interaction
integrals is controlled by the mean Fisher information. This step
does not require symmetry of the initial law or of the evolution.
-/

namespace JabinWang
open MeasureTheory Set Finset
open scoped ENNReal

variable {N d : ℕ}

private theorem average_bound (hN : 0 < N) {v I : Fin N → ℝ} {B C R : ℝ}
    (hB : 0 ≤ B) (hI : (∑ i, I i) / N ≤ R) (h : ∀ i, v i ≤ B * (C + I i)) :
    (∑ i, v i) / N ≤ B * (C + R) := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  refine (div_le_div_of_nonneg_right (sum_le_sum (s := univ) (fun i _ => h i)) hn.le).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_assoc, add_div, mul_div_cancel_left₀ _ hn.ne']
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hI) hB

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {φ : ℝ → (Fin 2 → Cell d) → ℝ} {D : Fin d → ℝ → (Fin 2 → Cell d) → ℝ}
  {M : ℝ → ℝ} {s t σ σN : ℝ}

theorem ParticleVersion.labels (hv : ParticleVersion ρ q t)
    (hp : ∀ u x, 0 ≤ q u x)
    (hn : ∀ u ∈ Icc 0 t, (∫ x, q u x ∂Measure.pi fun _ => torusVolume d) = 1)
    (hs : s ∈ Icc 0 t) {k : ℕ} (a : Fin k ↪ Fin N) :
    MeasurePreserving (projectLabels a)
      (particleLaw (Measure.pi fun _ => torusVolume d) q s) (marginalLaw ρ s a) := by
  rw [marginalLaw, (hv.marginal a).law hs.2]
  exact particleLaw_projectLabels hs.1 hv.measurable' hp
    (fun u hu => hn u (Icc_subset_Icc_right hs.2 hu)) a

/-- Any score budget controls the projected pair products. The law may
be specified by a version, so an exceptional time cannot affect the
claim. -/
theorem ParticleTestingData.pair_average {e : Fin d → E} {R : ℝ}
    (hp : ParticleTestingData q w e F t) (hv : ParticleVersion ρ q t)
    (hN : 0 < N) (he : Orthonormal ℝ e)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hφ : PairSobolev φ D M t)
    (hs : s ∈ Icc 0 t) (hf : FisherData q w s)
    (hb : scoreEnergy (particleLaw (Measure.pi fun _ => torusVolume d) q s)
      (densityScore q w) / N ≤ R) :
    0 ≤ 1 + s + R ∧ (∀ a : Fin 2 ↪ Fin N, PairProduct (marginalLaw ρ s a) φ κ) ∧
      ∀ A : Fin N → (Fin 2 ↪ Fin N), (∀ i, A i 0 = i) →
        (∑ i, pairKernelNorm (marginalLaw ρ s (A i)) φ κ) / N ≤
          frobeniusNegativeNorm κ * (1 + s + R) := by
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  have hall (a : Fin 2 ↪ Fin N) := hp.pair_product he hs hf hk hd hφ a
    (hv.labels hp.nonneg hp.mass hs a)
  refine ⟨add_nonneg (add_nonneg zero_le_one hs.1)
    ((div_nonneg (scoreEnergy_nonneg _ _) (Nat.cast_nonneg N)).trans hb),
    fun a => (hall a).1, ?_⟩
  intro A ha
  refine average_bound hN (I := fun i => ∫ z, ‖densityScore q w i z‖ ^ 2 ∂particleLaw m q s)
    (frobeniusNegativeNorm_nonneg _) hb fun i => ?_
  have hi := (hall (A i)).2
  rw [ha i] at hi
  exact hi

/-- Every pair admits the product. For a family of pairs, average
over the first label and choose its partner arbitrarily. -/
theorem proposition1_ten_average (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hle : σ ≤ σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (h : EntropySolution ρ e F f κ σN t) (hφ : PairSobolev φ D M t) (hs : s ∈ Icc 0 t) :
    let m := Measure.pi (fun _ : Fin N => torusVolume d)
    let R := 1 + s + fisherBudget N (logPairing m (ρ 0) (ρ 0)) κ f σ s
    0 ≤ R ∧ (∀ a : Fin 2 ↪ Fin N, PairProduct (marginalLaw ρ s a) φ κ) ∧
    ∀ A : Fin N → (Fin 2 ↪ Fin N), (∀ i, A i 0 = i) →
      (∑ i, pairKernelNorm (marginalLaw ρ s (A i)) φ κ) / N ≤ frobeniusNegativeNorm κ * R := by
  intro m R
  obtain ⟨w, hw⟩ := h
  obtain ⟨q, hv, hq, _⟩ := hw.selection hN ht (hσ.trans_le hle) e hk hd hF h0
  have hq0 := hv.initial_absolute.symm.trans_ne h0
  have hp := hq.testing (hσ.trans_le hle) e.orthonormal hq0 hq.nonneg hq.mass
  have hf := (hq.finiteAt hq0 s hs).fisher
  have hb := hq.score_bound hN hσ hle e.orthonormal hk hd hF hq0 hs
  have he : logPairing m (q 0) (q 0) = logPairing m (ρ 0) (ρ 0) :=
    (absoluteKL_formula hq.initial.1 hq.initial.2).2.symm.trans
      ((congrArg ENNReal.toReal hv.initial_absolute.symm).trans
        (absoluteKL_formula hw.initial.1 hw.initial.2).2)
  change scoreEnergy (particleLaw m q s) (densityScore q w) / N ≤
    fisherBudget N (logPairing m (q 0) (q 0)) κ f σ s at hb
  rw [he] at hb
  exact hp.pair_average hv hN e.orthonormal hk hd hφ hs hf hb

end JabinWang
