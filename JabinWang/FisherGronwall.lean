import JabinWang.ScoreDissipation

/-!
# Grönwall with the nonnegative terms retained

The absolute entropy defect and the unused part of the relative
Fisher information both stay on the left. Only the interaction term
needs the almost everywhere time estimate.
-/

namespace JabinWang
open MeasureTheory Set

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Y : Type*} [MeasurableSpace Y] {m : Measure Y} [SigmaFinite m]
  {q : ℝ → Y → ℝ} {u b : Fin N → ℝ × Y → E} {I H D C R : ℝ → ℝ}
  {σ σN β s t A L B : ℝ}

/-- The integral comparison uses C alone and retains R at the endpoint. -/
theorem shiftedUpper_remainder (N : ℕ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hc : ContinuousOn C (Icc 0 t)) (hr : ∀ s ∈ Icc 0 t, 0 ≤ R s)
    (hh : ∀ s ∈ Icc 0 t, C s + R s ≤ C 0 + B * s +
      A * ∫ a in (0 : ℝ)..s, (C a + 1 / (N : ℝ))) :
    ∀ s ∈ Icc 0 t, C s + R s ≤ shiftedUpper N (C 0) A B s := by
  intro s hs
  have hsub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
  have hi : IntervalIntegrable (fun a => C a + 1 / (N : ℝ)) volume 0 s :=
    ((hc.mono hsub).intervalIntegrable_of_Icc hs.1).add intervalIntegrable_const
  have hm := integral_gronwall_majorant_ae (A := C 0 + 1 / N + B * s) hs.1 hA hi (by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with a ha
    linarith only [hh a (hsub ha), hr a (hsub ha), mul_le_mul_of_nonneg_left ha.2 hB])
  unfold shiftedUpper
  linarith only [hh s hs, hm]

theorem ScoreEvolution.estimate (h : ScoreEvolution m q u b I H D σ σN t)
    (hN : 0 < N) (hσN : 0 < σN) (hβ : β ≤ diffusionWeight σ σN)
    (hA : 0 ≤ A) (hm : Measurable (Function.uncurry q)) (hp : ∀ a x, 0 ≤ q a x)
    (hn : ∀ a ∈ Icc 0 t, (∫ x, q a x ∂m) = 1)
    (hb : ∀ i a, a ∈ Icc 0 t → ∀ x, ‖b i (a, x)‖ ≤ L)
    (hd : ∀ a ∈ Icc 0 t, 0 ≤ D a) (hz : D 0 = 0)
    (hi : ∀ᵐ a ∂volume.restrict (Icc 0 t), I a - β * spatialFisher m q (u - b) a ≤
      A * (H a + 1 / N)) :
    ∀ s ∈ Icc 0 t, H s + D s / N +
        (diffusionWeight σ σN - β) * relativeInformation m q u b s ≤
      shiftedUpper N (H 0) A (viscosityRate σ σN L) s := by
  let C := fun a => H a + D a / N
  let R := fun a => (diffusionWeight σ σN - β) * relativeInformation m q u b a
  have hzero : H 0 = C 0 := by simp [C, hz]
  have hr (s) (_ : s ∈ Icc 0 t) : 0 ≤ R s :=
    mul_nonneg (sub_nonneg.mpr hβ) (relativeInformation_nonneg m q u b s)
  rw [hzero]
  refine shiftedUpper_remainder N hA (viscosityRate_nonneg σ L hσN) h.continuous hr ?_
  intro s hs
  have hsub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
  have hμ := particleLaw_mono m q hs.2
  obtain ⟨he, hf⟩ := scoreEnergy_sub_eq_integral_spatialFisher hs.1 hm hp
    (fun i => (h.particle i).mono_measure hμ) (fun i => (h.reference i).mono_measure hμ)
  have hrel : relativeInformation m q u b s =
      ∫ a in (0 : ℝ)..s, spatialFisher m q (u - b) a := he
  have hI := h.interaction.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc hs))
  have hc : IntervalIntegrable (fun a => C a + 1 / N) volume 0 s :=
    ((h.continuous.mono hsub).intervalIntegrable_of_Icc hs.1).add intervalIntegrable_const
  have hbound := intervalIntegral.integral_mono_ae_restrict hs.1
    (hI.sub (hf.const_mul β)) (hc.const_mul A) (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hi,
        ae_restrict_mem measurableSet_Icc] with a ha has
      exact ha.trans (mul_le_mul_of_nonneg_left (add_le_add_right
        (le_add_of_nonneg_right (div_nonneg (hd a (hsub has)) (Nat.cast_nonneg N))) _) hA))
  rw [intervalIntegral.integral_sub hI (hf.const_mul β), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ← hrel] at hbound
  have hdiff := scoreDiffusion_bound hN hσN hs hm hp hn h.particle h.reference hb σ
  change C s + R s ≤ C 0 + _ + A * ∫ a in (0 : ℝ)..s, (C a + 1 / N)
  have hic : C s = H 0 + (∫ a in (0 : ℝ)..s, I a) +
      scoreDiffusion (particleLaw m q s) u b σ σN / N := h.identity s hs
  unfold R
  linarith only [hic, hdiff, hbound, hzero]

end JabinWang
