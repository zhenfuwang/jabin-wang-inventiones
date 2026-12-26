import JabinWang.Theorem1Fields

/-!
# From the spatial interaction to space-time pairings

The centered matrix and vector potentials have one empirical average each.
The second normalization is the entropy normalization. The change of
measure below keeps the two factors separate, including for one particle.
-/

namespace JabinWang
open MeasureTheory Finset Set InteractionFields
open scoped RealInnerProductSpace ENNReal

variable {X E : Type*} [MeasurableSpace X] {N d : ℕ}

/-- Averaging the row fluctuation subtracts the entire convolution. -/
theorem empiricalRowMean_centered (μ : Measure X) (V : X → X → ℝ)
    (i : Fin N) (x : Fin N → X) :
    empiricalRowMean (rowFluctuation μ V) i x =
      empiricalRowMean V i x - ∫ w, V (x i) w ∂μ := by
  have hn : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr i.pos).ne'
  simp only [empiricalRowMean, rowFluctuation, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hn]

/-- With the zero-diagonal convention only the raw sum loses its diagonal.
The convolution is still subtracted once, also for `N = 1`. -/
theorem empiricalRowMean_offDiagonal (μ : Measure X) (V : X → X → ℝ)
    (hz : ∀ z, V z z = 0) (i : Fin N) (x : Fin N → X) :
    empiricalRowMean (rowFluctuation μ V) i x =
      (∑ j ∈ univ.erase i, V (x i) (x j)) / N - ∫ w, V (x i) w ∂μ := by
  rw [empiricalRowMean_centered, empiricalRowMean,
    ← sum_erase_add _ (fun j => V (x i) (x j)) (mem_univ i), hz, add_zero]

/-- Reference law at one time. -/
noncomputable def referenceLaw (ν : Measure X) (r : ℝ → X → ℝ) (s : ℝ) : Measure X :=
  ν.withDensity fun x => ENNReal.ofReal (r s x)

/-- The empirical matrix coefficient after subtracting the mean field. -/
noncomputable def matrixFluctuation (ν : Measure X) (r : ℝ → X → ℝ)
    (P : ℝ → InteractionFields X d) (i : Fin N) (k : Fin (d * d)) (z : ℝ × (Fin N → X)) : ℝ :=
  empiricalRowMean (rowFluctuation (referenceLaw ν r z.1) ((P z.1).V k)) i z.2

/-- Contraction of the empirical matrix with the normalized Hessian. -/
noncomputable def curvatureTerm (ν : Measure X) (r : ℝ → X → ℝ)
    (P : ℝ → InteractionFields X d) (z : ℝ × (Fin N → X)) : ℝ :=
  meanInteraction (tensorKernel (referenceLaw ν r z.1) (P z.1).V
    (fun k x => (P z.1).hess k x / r z.1 x) (fun _ _ => 0)) z.2

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Mean vector potential at the reference law. -/
noncomputable def meanPotential (ν : Measure X) (r : ℝ → X → ℝ)
    (P : ℝ → InteractionFields X d) (e : Fin d → E) (i : Fin N) (z : ℝ × (Fin N → X)) : E :=
  ∑ k, (∫ y, (P z.1).U k (z.2 i) y ∂referenceLaw ν r z.1) • e k

/-- First contraction in Lemma 3, before applying Young's inequality. -/
noncomputable def matrixScoreTerm (ν : Measure X) (r : ℝ → X → ℝ)
    (P : ℝ → InteractionFields X d) (e : Fin d → E)
    (a : Fin N → ℝ × (Fin N → X) → E) (i : Fin N) (z : ℝ × (Fin N → X)) : ℝ :=
  ∑ k, ⟪a i z, matrixDirections e (fun j x => (P z.1).grad j x / r z.1 x) k (z.2 i)⟫ *
    matrixFluctuation ν r P i k z

theorem vector_score_expansion (ν : Measure X) (r : ℝ → X → ℝ)
    (P : ℝ → InteractionFields X d) (e : Fin d → E)
    (a : Fin N → ℝ × (Fin N → X) → E) (i : Fin N) (z : ℝ × (Fin N → X)) :
    (∑ k, ⟪a i z, e k⟫ * empiricalRowMean
      (rowFluctuation (referenceLaw ν r z.1) ((P z.1).U k)) i z.2) =
    ⟪a i z, empiricalPotential e P i z - meanPotential ν r P e i z⟫ := by
  simp only [empiricalRowMean_centered, empiricalPotential, meanPotential,
    inner_sub_right, inner_sum, real_inner_smul_right, mul_sub, sum_sub_distrib]
  simp only [mul_comm]

variable {ν : Measure X} {ρ : ℝ → (Fin N → X) → ℝ} {r : ℝ → X → ℝ}
  {t : ℝ} {P : ℝ → InteractionFields X d} {e : Fin d → E}
  {u : Fin N → ℝ × (Fin N → X) → E}

section Fubini
variable {Y : Type*} [MeasurableSpace Y] {m : Measure Y} [SigmaFinite m]
  {p : ℝ → Y → ℝ} {g : ℝ × Y → ℝ}

/-- Disintegrate one observable under the particle law. -/
theorem particleLaw_integral (ht : 0 ≤ t) (hm : Measurable (Function.uncurry p))
    (hp : ∀ s x, 0 ≤ p s x) (hi : Integrable g (particleLaw m p t)) :
    (∫ z, g z ∂particleLaw m p t) = ∫ s in (0 : ℝ)..t, ∫ x, p s x * g (s, x) ∂m ∧
    IntervalIntegrable (fun s => ∫ x, p s x * g (s, x) ∂m) volume 0 t := by
  let w := fun z : ℝ × Y => ENNReal.ofReal (p z.1 z.2)
  have hw : Measurable w := hm.ennreal_ofReal
  have hfin : ∀ᵐ z ∂(volume.restrict (Ioc 0 t)).prod m, w z < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have h : Integrable (fun z : ℝ × Y => p z.1 z.2 * g z)
      ((volume.restrict (Ioc 0 t)).prod m) := by
    simpa only [w, ENNReal.toReal_ofReal (hp _ _), smul_eq_mul] using
      (integrable_withDensity_iff_integrable_smul' hw hfin).mp hi
  constructor
  · rw [intervalIntegral.integral_of_le ht, particleLaw,
      integral_withDensity_eq_integral_toReal_smul hw hfin]
    simp only [w, ENNReal.toReal_ofReal (hp _ _), smul_eq_mul]
    exact integral_prod _ h
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    exact h.integral_prod_left

end Fubini

variable [IsProbabilityMeasure ν]

/-- Use the product reference law for the spatial integral and the particle
law for the space-time integral. -/
theorem particleLaw_product_integral (ht : 0 ≤ t) (hm : Measurable (Function.uncurry ρ))
    (hp : ∀ s x, 0 ≤ ρ s x)
    (hr : ∀ s ∈ Icc 0 t, (∀ x, 0 < r s x) ∧ Measurable (r s) ∧ (∫ x, r s x ∂ν) = 1)
    {g : ℝ × (Fin N → X) → ℝ} (hi : Integrable g (particleLaw (Measure.pi fun _ => ν) ρ t)) :
    let F := fun s => ∫ x, ρ s x / productDensity N (r s) x * g (s, x)
      ∂(Measure.pi fun _ => referenceLaw ν r s)
    (∫ z, g z ∂particleLaw (Measure.pi fun _ => ν) ρ t) = (∫ s in (0 : ℝ)..t, F s) ∧
      IntervalIntegrable F volume 0 t := by
  intro F
  obtain ⟨he, hint⟩ := particleLaw_integral ht hm hp hi
  have hF : F =ᵐ[volume.restrict (Ioc 0 t)]
      fun s => ∫ x, ρ s x * g (s, x) ∂(Measure.pi fun _ => ν) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    obtain ⟨hs0, hsm, hs1⟩ := hr s (Ioc_subset_Icc_self hs)
    have hpos (x : Fin N → X) : 0 < productDensity N (r s) x :=
      Finset.prod_pos fun _ _ => hs0 _
    have h := ratio_change (ρ := ρ s) (ae_of_all _ fun x => (hpos x).le)
      (integral_productDensity N hs1) (ae_of_all _ fun x hx => ((hpos x).ne' hx).elim)
      (fun x => g (s, x))
    rw [withDensity_productDensity N (fun z => (hs0 z).le) hsm hs1] at h
    exact h.1
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht] at hint
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht, he,
    intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
  exact ⟨integral_congr_ae hF.symm, hint.congr_fun_ae hF.symm⟩

private noncomputable def sliceIntegral (ν : Measure X) (ρ : ℝ → (Fin N → X) → ℝ)
    (r : ℝ → X → ℝ) (g : ℝ × (Fin N → X) → ℝ) (s : ℝ) :=
  ∫ x, ρ s x / productDensity N (r s) x * g (s, x) ∂(Measure.pi fun _ => referenceLaw ν r s)

private theorem time_sum (ht : 0 ≤ t) (hm : Measurable (Function.uncurry ρ))
    (hp : ∀ s x, 0 ≤ ρ s x)
    (hr : ∀ s ∈ Icc 0 t, (∀ x, 0 < r s x) ∧ Measurable (r s) ∧ (∫ x, r s x ∂ν) = 1)
    {g : Fin N → ℝ × (Fin N → X) → ℝ}
    (hi : ∀ i, Integrable (g i) (particleLaw (Measure.pi fun _ => ν) ρ t)) :
    (∑ i, ∫ z, g i z ∂particleLaw (Measure.pi fun _ => ν) ρ t) / N =
      (∫ s in (0 : ℝ)..t, (∑ i, sliceIntegral ν ρ r (g i) s) / N) ∧
    IntervalIntegrable (fun s => (∑ i, sliceIntegral ν ρ r (g i) s) / N) volume 0 t := by
  have h (i : Fin N) := particleLaw_product_integral ht hm hp hr (hi i)
  have hj (i : Fin N) (_ : i ∈ Finset.univ) :
      IntervalIntegrable (sliceIntegral ν ρ r (g i)) volume 0 t := (h i).2
  constructor
  · rw [intervalIntegral.integral_div, intervalIntegral.integral_finset_sum hj]
    exact congrArg (· / (N : ℝ)) (sum_congr rfl fun i _ => (h i).1)
  · apply IntervalIntegrable.div_const
    rw [show (fun x => ∑ i, sliceIntegral ν ρ r (g i) x) = (∑ i, sliceIntegral ν ρ r (g i)) by
      funext x; rw [Finset.sum_apply]]
    exact IntervalIntegrable.sum Finset.univ hj

/-- Time integration of the two score terms and the Hessian contraction.
The assumptions also imply time integrability of their normalized sum. -/
theorem reducedInteraction_integral (ht : 0 ≤ t) (hm : Measurable (Function.uncurry ρ))
    (hp : ∀ s x, 0 ≤ ρ s x)
    (hr : ∀ s ∈ Icc 0 t, (∀ x, 0 < r s x) ∧ Measurable (r s) ∧ (∫ x, r s x ∂ν) = 1)
    (ha : ∀ i, Integrable
      (matrixScoreTerm ν r P e (u - referenceScore e r P) i)
      (particleLaw (Measure.pi fun _ => ν) ρ t))
    (hb : Integrable (curvatureTerm ν r P)
      (particleLaw (Measure.pi (fun _ : Fin N => ν)) ρ t))
    (hc : ∀ i : Fin N, Integrable (fun z : ℝ × (Fin N → X) =>
      ⟪u i z - referenceScore e r P i z, empiricalPotential e P i z - meanPotential ν r P e i z⟫)
      (particleLaw (Measure.pi fun _ => ν) ρ t)) :
    let μ := particleLaw (Measure.pi fun _ => ν) ρ t
    let a := u - referenceScore e r P
    (∫ s in (0 : ℝ)..t, reducedInteraction ν ρ r u e P s) =
      ((∑ i, ∫ z, matrixScoreTerm ν r P e a i z ∂μ) + (∫ z, curvatureTerm ν r P z ∂μ) +
        scoreCross μ a (empiricalPotential e P - meanPotential ν r P e)) / N ∧
    IntervalIntegrable (reducedInteraction ν ρ r u e P) volume 0 t := by
  intro μ a
  let g := matrixScoreTerm ν r P e a
  let b := curvatureTerm (N := N) ν r P
  let w := fun (i : Fin N) (z : ℝ × (Fin N → X)) =>
    ⟪a i z, empiricalPotential e P i z - meanPotential ν r P e i z⟫
  have heq : reducedInteraction ν ρ r u e P = fun s =>
      (∑ i, sliceIntegral ν ρ r (g i) s) / N + sliceIntegral ν ρ r b s / N +
      (∑ i, sliceIntegral ν ρ r (w i) s) / N := by
    funext s
    have hw (i : Fin N) (x : Fin N → X) := vector_score_expansion ν r P e a i (s, x)
    unfold reducedInteraction spatialInteraction interaction scoreFluctuation
    change _ + _ + ((∑ i, ∫ x, ρ s x / productDensity N (r s) x *
      (∑ k, ⟪a i (s, x), e k⟫ * empiricalRowMean
        (rowFluctuation (referenceLaw ν r s) ((P s).U k)) i x)
        ∂(Measure.pi fun _ => referenceLaw ν r s)) / N) = _
    simp only at hw
    simp_rw [hw]
    rfl
  obtain ⟨h₁, i₁⟩ := time_sum (g := g) ht hm hp hr ha
  have h₂ : (∫ z, b z ∂μ) = ∫ s in (0 : ℝ)..t, sliceIntegral ν ρ r b s :=
    (particleLaw_product_integral ht hm hp hr hb).1
  have i₂ := (show IntervalIntegrable (sliceIntegral ν ρ r b) volume 0 t from
    (particleLaw_product_integral ht hm hp hr hb).2).div_const (N : ℝ)
  obtain ⟨h₃, i₃⟩ := time_sum (g := w) ht hm hp hr hc
  rw [heq]
  refine ⟨?_, (i₁.add i₂).add i₃⟩
  rw [intervalIntegral.integral_add (i₁.add i₂) i₃, intervalIntegral.integral_add i₁ i₂,
    intervalIntegral.integral_div (N : ℝ) (sliceIntegral ν ρ r b), ← h₁, ← h₂, ← h₃,
    ← add_div, ← add_div]
  rfl

end JabinWang
