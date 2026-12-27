import JabinWang.ScoreEvolution

/-!
# Relative Fisher information retained by the diffusion estimate

Matching diffusivities give the full coefficient. For unequal
diffusivities, half of the particle coefficient bounds the signed
cross term and the other half controls relative Fisher information.
-/

namespace JabinWang
open MeasureTheory Set

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {u b : Fin N → Ω → E} {σ σN θ s t L : ℝ}

noncomputable def diffusionWeight (σ σN : ℝ) : ℝ :=
  if σ = σN then σN else σN / 2

theorem half_le_diffusionWeight (σ : ℝ) (hσN : 0 ≤ σN) :
    σN / 2 ≤ diffusionWeight σ σN := by
  unfold diffusionWeight
  split <;> linarith

theorem scoreDiffusion_le (hσN : 0 < σN)
    (hu : ∀ i, MemLp (u i) 2 μ) (hb : ∀ i, MemLp (b i) 2 μ) :
    scoreDiffusion μ u b σ σN ≤
      -diffusionWeight σ σN * scoreEnergy μ (u - b) +
        (σ - σN) ^ 2 / (2 * σN) * scoreEnergy μ b := by
  by_cases h : σ = σN
  · simp [scoreDiffusion, diffusionWeight, h]
  have hi := diffusion_quadratic (σ := σ) hu hb rfl hσN le_rfl
  have he := score_completion hu hb rfl
  rw [scoreDiffusion, diffusionWeight, if_neg h]
  linarith only [hi, congrArg (σN * ·) he]

variable {Y : Type*} [MeasurableSpace Y] {m : Measure Y} {q : ℝ → Y → ℝ}
  {a v : Fin N → ℝ × Y → E}

/-- Time-integrated relative Fisher information per particle. -/
noncomputable def relativeInformation (m : Measure Y) (q : ℝ → Y → ℝ)
    (a v : Fin N → ℝ × Y → E) (s : ℝ) : ℝ :=
  scoreEnergy (particleLaw m q s) (a - v) / N

omit [InnerProductSpace ℝ E] in
theorem relativeInformation_nonneg (m : Measure Y) (q : ℝ → Y → ℝ)
    (a v : Fin N → ℝ × Y → E) (s : ℝ) : 0 ≤ relativeInformation m q a v s :=
  div_nonneg (scoreEnergy_nonneg _ _) (Nat.cast_nonneg _)

theorem scoreDiffusion_bound [SigmaFinite m] (hN : 0 < N) (hσN : 0 < σN)
    (hs : s ∈ Icc 0 t) (hm : Measurable (Function.uncurry q)) (hp : ∀ a x, 0 ≤ q a x)
    (hn : ∀ a ∈ Icc 0 t, (∫ x, q a x ∂m) = 1)
    (ha : ∀ i, MemLp (a i) 2 (particleLaw m q t))
    (hv : ∀ i, MemLp (v i) 2 (particleLaw m q t))
    (hb : ∀ i u, u ∈ Icc 0 t → ∀ x, ‖v i (u, x)‖ ≤ L) (σ : ℝ) :
    scoreDiffusion (particleLaw m q s) a v σ σN / N +
      diffusionWeight σ σN * relativeInformation m q a v s ≤ viscosityRate σ σN L * s := by
  have hsub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
  have hμ := particleLaw_mono m q hs.2
  have hs' := scoreDiffusion_le (σ := σ) hσN
    (fun i => (ha i).mono_measure hμ) (fun i => (hv i).mono_measure hμ)
  have he := scoreEnergy_le_of_bound hs.1 hm hp (fun u hu => hn u (hsub hu))
    (fun i => (hv i).mono_measure hμ) (fun i u hu => hb i u (hsub hu))
  have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [relativeInformation, ← mul_div_assoc, ← add_div, div_le_iff₀ hpos, viscosityRate]
  linarith only [hs', mul_le_mul_of_nonneg_left he
    (show 0 ≤ (σ - σN) ^ 2 / (2 * σN) by positivity)]

end JabinWang
