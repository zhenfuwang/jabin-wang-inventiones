import JabinWang.SlabEquation

/-!
# Score duality for the mean potential

Translate smooth periodic tests by the convolution variable. Fubini's
theorem and dominated convergence then extend the coordinate score
identity to convolutions with bounded measurable potentials. Only the
reference density and its spatial derivative need to be approximated.
-/

namespace JabinWang
open MeasureTheory Filter
open scoped RealInnerProductSpace ContDiff Topology

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The particle score tested against a single coordinate of a smooth
periodic one-particle test. -/
def CoordinateScore (μ : Measure (ℝ × (Fin N → Cell d)))
    (u : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E) : Prop :=
  ∀ i j (φ : ℝ × Cell d → ℝ), ContDiff ℝ ∞ φ → SpacePeriodic φ →
    (∫ z, spacePartial j φ (timePosition i z) ∂μ) =
      -(∫ z, ⟪u i z, e j⟫ * φ (timePosition i z) ∂μ)

variable {μ : Measure (ℝ × (Fin N → Cell d))}
  {u : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}

private theorem shifted_score (h : CoordinateScore μ u e) (j : Fin d) (i : Fin N)
    {φ : ℝ × Cell d → ℝ} (hd : ContDiff ℝ ∞ φ) (hp : SpacePeriodic φ) (y : Cell d) :
    (∫ z, spacePartial j φ (z.1, z.2 i - y) ∂μ) =
      -(∫ z, ⟪u i z, e j⟫ * φ (z.1, z.2 i - y) ∂μ) := by
  let ψ := fun z : ℝ × Cell d => φ (z + (0, -y))
  have hψ : ContDiff ℝ ∞ ψ := hd.comp (contDiff_id.add contDiff_const)
  have hper : SpacePeriodic ψ := by
    intro b z
    unfold ψ
    rw [add_right_comm, hp b (z + (0, -y))]
  have hpart (z : ℝ × Cell d) : spacePartial j ψ z = spacePartial j φ (z + (0, -y)) := by
    unfold spacePartial ψ
    rw [fderiv_comp_add_right]
  have he (z : ℝ × (Fin N → Cell d)) : timePosition i z + (0, -y) = (z.1, z.2 i - y) := by
    simp [timePosition, sub_eq_add_neg]
  have htest := h i j ψ hψ hper
  simp_rw [hpart, ψ, he] at htest
  exact htest

/-- For bounded approximants and an integrable weight, one may integrate
first in the particle variable and take the limit in the opposite order. -/
private theorem tendsto_weighted_swap {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {m : Measure X} {ν : Measure Y} [SFinite m] [SFinite ν]
    {w f : X × Y → ℝ} {g : ℕ → X × Y → ℝ} {C : ℝ}
    (hw : Integrable w (m.prod ν)) (hf : Measurable f)
    (hg : ∀ n, Measurable (g n)) (hC : ∀ n z, ‖g n z‖ ≤ C)
    (hl : ∀ᵐ z ∂m.prod ν, Tendsto (fun n => g n z) atTop (𝓝 (f z))) :
    Tendsto (fun n => ∫ y, ∫ x, w (x, y) * g n (x, y) ∂m ∂ν)
      atTop (𝓝 (∫ x, ∫ y, w (x, y) * f (x, y) ∂ν ∂m)) := by
  have hb := hw.norm.mul_const C
  have hle (n z) : ‖w z * g n z‖ ≤ ‖w z‖ * C := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC n z) (norm_nonneg _)
  have hi (n) : Integrable (fun z => w z * g n z) (m.prod ν) :=
    hb.mono' (hw.aestronglyMeasurable.mul (hg n).aestronglyMeasurable) (ae_of_all _ (hle n))
  have ht : Integrable (fun z => w z * f z) (m.prod ν) := by
    refine hb.mono' (hw.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
    filter_upwards [hl] with z hz
    exact le_of_tendsto (tendsto_const_nhds.mul hz).norm (Eventually.of_forall fun n => hle n z)
  have h := tendsto_integral_of_dominated_convergence (F := fun n z => w z * g n z)
    (f := fun z => w z * f z) (fun z => ‖w z‖ * C) (fun n => (hi n).aestronglyMeasurable)
    hb (fun n => ae_of_all _ (hle n)) (hl.mono fun _ hz => tendsto_const_nhds.mul hz)
  simp_rw [integral_prod _ ht, integral_prod_symm _ (hi _)] at h
  exact h

/-- Testing the particle score against a convolution transfers the
spatial derivative to the reference density, even for a merely bounded
measurable convolution kernel. -/
theorem coordinateScore_convolution [IsFiniteMeasure μ] (h : CoordinateScore μ u e)
    (hu : ∀ i, MemLp (u i) 2 μ) (j : Fin d) (i : Fin N)
    {U : Cell d → ℝ} (hm : Measurable U) (hb : ∃ B, ∀ x, |U x| ≤ B)
    {r a : ℝ × Cell d → ℝ} (hr : Measurable r) (ha : Measurable a)
    (happ : ∃ φ : ℕ → ℝ × Cell d → ℝ, (∀ n, ContDiff ℝ ∞ (φ n)) ∧
      (∀ n, SpacePeriodic (φ n)) ∧
      (∃ C : ℝ, ∀ n z, ‖φ n z‖ ≤ C ∧ ‖spacePartial j (φ n) z‖ ≤ C) ∧
      ∀ᵐ z ∂μ.prod (torusVolume d),
        Tendsto (fun n => φ n (z.1.1, z.1.2 i - z.2)) atTop
          (𝓝 (r (z.1.1, z.1.2 i - z.2))) ∧
        Tendsto (fun n => spacePartial j (φ n) (z.1.1, z.1.2 i - z.2)) atTop
          (𝓝 (a (z.1.1, z.1.2 i - z.2)))) :
    (∫ z, (∫ y, U y * a (z.1, z.2 i - y) ∂torusVolume d) ∂μ) =
      -(∫ z, ⟪u i z, e j⟫ * (∫ y, U y * r (z.1, z.2 i - y) ∂torusVolume d) ∂μ) := by
  obtain ⟨φ, hd, hp, ⟨C, hC⟩, hl⟩ := happ
  obtain ⟨B, hB⟩ := hb
  let S := fun z : (ℝ × (Fin N → Cell d)) × Cell d => (z.1.1, z.1.2 i - z.2)
  have hS : Measurable S := by unfold S; fun_prop
  have hU : Integrable U (torusVolume d) := Integrable.of_bound hm.aestronglyMeasurable B
    (ae_of_all _ fun y => by simpa only [Real.norm_eq_abs] using hB y)
  have hs : Integrable (fun z => ⟪u i z, e j⟫) μ :=
    ((hu i).integrable (by norm_num)).inner_const _
  have hpart (n) : Continuous (spacePartial j (φ n)) :=
    ((hd n).continuous_fderiv (by simp)).clm_apply continuous_const
  have hA := tendsto_weighted_swap (g := fun n => spacePartial j (φ n) ∘ S)
    (hU.comp_snd μ) (ha.comp hS) (fun n => (hpart n).measurable.comp hS)
    (fun n z => (hC n (S z)).2) (hl.mono fun _ hz => hz.2)
  have hR := tendsto_weighted_swap (g := fun n => φ n ∘ S)
    (hs.mul_prod hU) (hr.comp hS) (fun n => (hd n).continuous.measurable.comp hS)
    (fun n z => (hC n (S z)).1) (hl.mono fun _ hz => hz.1)
  dsimp only [Function.comp_apply, S] at hA hR
  simp_rw [mul_assoc, integral_const_mul] at hR
  apply tendsto_nhds_unique hA
  refine hR.neg.congr' (Eventually.of_forall fun n => ?_)
  rw [← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [integral_const_mul, shifted_score h j i (hd n) (hp n) y, mul_neg]
  simp_rw [mul_left_comm (⟪u i _, e j⟫) (U y), integral_const_mul]

end JabinWang
