import JabinWang.PairTestLaw
import JabinWang.RelativeScore

/-!
# Weak pair tests in the relative-coordinate identity

Smoothing is only spatial. Each time slice can use its own approximants.
The multipliers in both integrals are integrable by the square bound on
the score and boundedness of smooth periodic functions.
-/

namespace JabinWang
open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

private theorem pair_identity_limit {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {U V W b c : X → ℝ} {M : ℝ} {g D : ℕ → X → ℝ}
    (hU : Integrable U μ) (hV : Integrable V μ) (hW : Integrable W μ)
    (hm : ∀ n, Measurable (g n)) (hd : ∀ n, Measurable (D n))
    (hb : ∀ n x, |g n x| ≤ M ∧ |D n x| ≤ M)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 (b x)) ∧
      Tendsto (fun n => D n x) atTop (𝓝 (c x)))
    (he : ∀ n, (∫ x, g n x * U x ∂μ) = -(∫ x, g n x * V x + D n x * W x ∂μ)) :
    (∫ x, b x * U x ∂μ) = -(∫ x, b x * V x + c x * W x ∂μ) := by
  have h₁ : Tendsto (fun n => ∫ x, g n x * U x ∂μ) atTop (𝓝 (∫ x, b x * U x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => M * ‖U x‖)
      (fun n => (hm n).aestronglyMeasurable.mul hU.aestronglyMeasurable)
      (hU.norm.const_mul M) (fun n => ae_of_all _ fun x => ?_)
      (hl.mono fun _ hx => hx.1.mul_const _)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb n x).1 (norm_nonneg _)
  have h₂ : Tendsto (fun n => ∫ x, g n x * V x + D n x * W x ∂μ)
      atTop (𝓝 (∫ x, b x * V x + c x * W x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => M * ‖V x‖ + M * ‖W x‖)
      (fun n => ((hm n).aestronglyMeasurable.mul hV.aestronglyMeasurable).add
        ((hd n).aestronglyMeasurable.mul hW.aestronglyMeasurable))
      ((hV.norm.const_mul M).add (hW.norm.const_mul M)) (fun n => ae_of_all _ fun x => ?_)
      (hl.mono fun _ hx => (hx.1.mul_const _).add (hx.2.mul_const _))
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (hb n x).1 (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (hb n x).2 (norm_nonneg _))
  exact tendsto_nhds_unique (h₁.congr' (Eventually.of_forall he)) h₂.neg

variable {N d : ℕ} {ρ : ℝ → (Fin N → Cell d) → ℝ} {s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {φ : ℝ → (Fin 2 → Cell d) → ℝ} {D : Fin d → ℝ → (Fin 2 → Cell d) → ℝ}
  {M : ℝ}

theorem PairSlice.relative [IsFiniteMeasure (particleSlice ρ s)]
    (h : PairSlice (φ s) (fun j => D j s) M)
    (a : Fin 2 ↪ Fin N) (j : Fin d) (hj : JointScore (particleSlice ρ s) u e)
    (hu : MemLp (u (a 0)) 2 (particleSlice ρ s)) :
    RelativeCoordinate (particleSlice ρ s) (a 0) (a 1) j (pairPull a φ)
      (fun z => ⟪u (a 0) z, e j⟫ * pairPull a φ z + pairPull a (D j) z) := by
  intro ψ hψ
  let X := fun z : ℝ × (Fin N → Cell d) => z.2 (a 0) - z.2 (a 1)
  have hX : Measurable X := by unfold X; fun_prop
  have ht {f : Cell d → ℝ} (hf : PeriodicTest f) :
      MemLp (fun z => f (X z)) ⊤ (particleSlice ρ s) := by
    obtain ⟨C, hC⟩ := hf.bounded
    exact memLp_top_of_bound (hf.1.continuous.measurable.comp hX).aestronglyMeasurable C
      (ae_of_all _ fun z => hC (X z))
  have hV : Integrable (fun z => ⟪u (a 0) z, e j⟫ * ψ (X z)) (particleSlice ρ s) :=
    ((hu.integrable (by norm_num)).inner_const (𝕜 := ℝ) (e j)).mul_of_top_left (ht hψ)
  have hP : Measurable (fun z : ℝ × (Fin N → Cell d) => z.2 ∘ a) :=
    (labelProjection d a).continuous.measurable.comp measurable_snd
  obtain ⟨g, hg, hb, hl⟩ := h.approximation j
  refine Eq.trans (pair_identity_limit (g := fun n z => g n (z.2 ∘ a))
    (D := fun n z => jointPartial 0 j (g n) (z.2 ∘ a))
    (b := pairPull a φ) (c := pairPull a (D j)) (M := M)
    ((ht (hψ.partial j)).integrable le_top) hV ((ht hψ).integrable le_top)
    (fun n => (hg n).1.continuous.measurable.comp hP)
    (fun n => (partial_joint (hg n) 0 j).1.continuous.measurable.comp hP)
    (fun n z => hb n (z.2 ∘ a)) ?_ ?_) ?_
  · filter_upwards [particleSlice_projection ρ s a hl, particleSlice_time ρ s] with z hz he
    simp only [pairPull, he]
    exact hz
  · intro n
    have hil := a.injective.ne (by decide : (0 : Fin 2) ≠ 1)
    refine (hj.relative_product hil j hu ((hg n).project a) ψ hψ).trans ?_
    apply congrArg Neg.neg
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [(hg n).project_partial a 0 j]
    unfold X
    ring
  · apply congrArg Neg.neg
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    unfold X
    ring

end JabinWang
