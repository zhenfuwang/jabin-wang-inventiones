import JabinWang.InviscidDriftLimit

/-!
# Absolute pair integrability from the ordinary weak equation

A compact time cutoff first gives all one-particle derivative tests
on a strict prefix. With the absolute kernel as a measure weight,
the sine and cosine coordinate tests recover its total mass.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set Finset
open scoped ENNReal RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {e : Fin d → E} {F : Cell d → E}
  {K : Fin d → Cell d → ℝ} {t τ : ℝ}

def PairCurrent (ρ : ℝ → (Fin N → Cell d) → ℝ) (K : Fin d → Cell d → ℝ) (t : ℝ) : Prop :=
  ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ i l j,
    Integrable (fun z => K j (z.2 i - z.2 l)) (particleLaw (jointVolume N d) ρ s)

private theorem detect_weight {X : Type*} [MeasurableSpace X]
    {π : X → Cell d} {b : X → ℝ} {m : ℝ → Measure X} {ν : Measure ℝ} {j : Fin d}
    (he : Orthonormal ℝ e) (hπ : Measurable π) (hb : Measurable b)
    (h : ∀ ψ, PeriodicTest ψ → ∀ᵐ s ∂ν,
      Integrable (fun z => cellPartial j ψ (π z) * b z) (m s)) :
    ∀ᵐ s ∂ν, Integrable b (m s) := by
  let w := fun z => ENNReal.ofReal |b z|
  have hw : Measurable w := hb.abs.ennreal_ofReal
  have hf (s) : ∀ᵐ z ∂m s, w z < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have ht : ∀ᵐ s ∂ν, ExternalTests ((m s).withDensity w) π (fun _ => e j) e := by
    refine externalTests_of_ae (m := fun s => (m s).withDensity w) hπ fun ψ hψ => ?_
    filter_upwards [h ψ hψ] with s hs
    rw [integrable_withDensity_iff_integrable_smul' hw (hf s)]
    simp [orthonormal_iff_ite.mp he, w, ENNReal.toReal_ofReal, abs_nonneg]
    refine hs.norm.mono' (hb.abs.aestronglyMeasurable.mul
      ((hψ.partial j).1.continuous.measurable.comp hπ).aestronglyMeasurable) ?_
    filter_upwards with z
    simp [Real.norm_eq_abs, mul_comm]
  filter_upwards [ht] with s hs
  have hi := (integrable_withDensity_iff_integrable_smul' hw (hf s)).mp (hs.integrable_inner hπ j)
  refine (integrable_norm_iff hb.aestronglyMeasurable).mp (hi.congr (ae_of_all _ fun z => ?_))
  simp [w, ENNReal.toReal_ofReal, abs_nonneg, orthonormal_iff_ite.mp he, Real.norm_eq_abs]

private theorem pair_action (he : Orthonormal ℝ e)
    (h : FunctionParticleEquation ρ e F K τ t) (i l : Fin N) (hil : i ≠ l) (j : Fin d)
    (ψ : Cell d → ℝ) (hψ : PeriodicTest ψ) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), Integrable
      (fun z => cellPartial j ψ (z.2 i) * K j (z.2 i - z.2 l))
      (particleLaw (jointVolume N d) ρ s) := by
  apply ae_Icc_of_interior
  intro u hu
  obtain ⟨η, hη, h1⟩ := early_cutoff hu.1.le hu.2
  let p := fun x : Fin N → Cell d => ψ (x i)
  have hp := hψ.configuration i
  let g := fun z : ℝ × (Fin N → Cell d) => p z.2
  have hg : MovingConfiguration g := ⟨hp.1.comp contDiff_snd, fun _ => hp.2.1⟩
  have hi := h.1 _ (hg.mul_time hη.smooth) (hη.product g) i j l hil
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  refine (hi.mono_measure (particleLaw_mono _ ρ (hs.2.trans hu.2.le))).congr ?_
  filter_upwards [particleLaw_time (jointVolume N d) ρ s] with z hz
  have hone : η z.1 = 1 := (h1 _ (Icc_subset_Icc_right hs.2 hz)).eq_of_nhds
  have hd : fderiv ℝ p z.2 = (fderiv ℝ ψ (z.2 i)).comp (ContinuousLinearMap.proj i) :=
    ((hψ.1.differentiable (by simp) (z.2 i)).hasFDerivAt.comp z.2
      (hasFDerivAt_apply i z.2)).fderiv
  simp only [movingTest, g, hone, mul_one]
  simp [configurationTest, hd, sum_inner, real_inner_smul_left, orthonormal_iff_ite.mp he,
    cellPartial]

theorem pairCurrent_of_function (he : Orthonormal ℝ e)
    (h : FunctionParticleEquation ρ e F K τ t) (hp : ProbabilityData ρ t)
    (hm : ∀ j, Measurable (K j)) : PairCurrent ρ K t := by
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro l
  apply ae_all_iff.mpr
  intro j
  by_cases hil : i = l
  · subst l
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    letI := hp.spacetime_finite hs.2
    simpa only [sub_self] using (integrable_const (μ := particleLaw (jointVolume N d) ρ s) (K j 0))
  exact detect_weight (π := fun z : ℝ × (Fin N → Cell d) => z.2 i) he
    (by fun_prop) ((hm j).comp (by fun_prop)) (pair_action he h i l hil j)

theorem pairCurrent_of_bound {A : ℝ} (hp : ProbabilityData ρ t)
    (hm : ∀ j, Measurable (K j)) (hb : ∀ j x, |K j x| ≤ A) : PairCurrent ρ K t := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  letI := hp.spacetime_finite hs.2
  intro i l j
  exact (integrable_const A).mono'
    ((hm j).comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun _ => hb j _)

end JabinWang.Inviscid
