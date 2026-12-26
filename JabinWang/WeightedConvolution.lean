import JabinWang.MeanDuality
import JabinWang.ShiftedApproximation
import JabinWang.SobolevEmbedding

/-!
# Weighted coordinate tests for a convolution

A weak derivative identity with two integrable scalar weights transfers
to bounded convolutions by smooth approximation. On a time slice it
suffices to mollify the spatial variables of the reference density.
-/

namespace JabinWang
open MeasureTheory Filter
open scoped ContDiff Topology

variable {N d : ℕ}

/-- Integration by parts in a single particle coordinate with scalar
weights on both sides of the weak derivative identity. -/
def WeightedCoordinate (μ : Measure (ℝ × (Fin N → Cell d))) (i : Fin N) (j : Fin d)
    (b H : ℝ × (Fin N → Cell d) → ℝ) : Prop :=
  ∀ φ : ℝ × Cell d → ℝ, ContDiff ℝ ∞ φ → SpacePeriodic φ →
    (∫ z, b z * spacePartial j φ (timePosition i z) ∂μ) =
      -(∫ z, H z * φ (timePosition i z) ∂μ)

variable {μ : Measure (ℝ × (Fin N → Cell d))} {i : Fin N} {j : Fin d}
  {b H : ℝ × (Fin N → Cell d) → ℝ}

private theorem WeightedCoordinate.shift (h : WeightedCoordinate μ i j b H)
    {φ : ℝ × Cell d → ℝ} (hd : ContDiff ℝ ∞ φ) (hp : SpacePeriodic φ) (y : Cell d) :
    (∫ z, b z * spacePartial j φ (z.1, z.2 i - y) ∂μ) =
      -(∫ z, H z * φ (z.1, z.2 i - y) ∂μ) := by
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
  have htest := h ψ hψ hper
  simp_rw [hpart, ψ, he] at htest
  exact htest

/-- Transfer a weak coordinate identity to convolutions with a bounded
measurable kernel by approximation on the product space. -/
theorem WeightedCoordinate.convolution [IsFiniteMeasure μ] (h : WeightedCoordinate μ i j b H)
    (hb : Integrable b μ) (hH : Integrable H μ)
    {U : Cell d → ℝ} (hm : Measurable U) (hB : ∃ B, ∀ x, |U x| ≤ B)
    {r a : ℝ × Cell d → ℝ} (hr : Measurable r) (ha : Measurable a)
    (happ : ∃ φ : ℕ → ℝ × Cell d → ℝ, (∀ n, ContDiff ℝ ∞ (φ n)) ∧
      (∀ n, SpacePeriodic (φ n)) ∧
      (∃ C : ℝ, ∀ n z, ‖φ n z‖ ≤ C ∧ ‖spacePartial j (φ n) z‖ ≤ C) ∧
      ∀ᵐ z ∂μ.prod (torusVolume d),
        Tendsto (fun n => φ n (z.1.1, z.1.2 i - z.2)) atTop
          (𝓝 (r (z.1.1, z.1.2 i - z.2))) ∧
        Tendsto (fun n => spacePartial j (φ n) (z.1.1, z.1.2 i - z.2)) atTop
          (𝓝 (a (z.1.1, z.1.2 i - z.2)))) :
    (∫ z, b z * (∫ y, U y * a (z.1, z.2 i - y) ∂torusVolume d) ∂μ) =
      -(∫ z, H z * (∫ y, U y * r (z.1, z.2 i - y) ∂torusVolume d) ∂μ) := by
  obtain ⟨φ, hd, hp, ⟨C, hC⟩, hl⟩ := happ
  obtain ⟨B, hB⟩ := hB
  let S := fun z : (ℝ × (Fin N → Cell d)) × Cell d => (z.1.1, z.1.2 i - z.2)
  have hS : Measurable S := by unfold S; fun_prop
  have hU : Integrable U (torusVolume d) := Integrable.of_bound hm.aestronglyMeasurable B
    (ae_of_all _ fun y => by simpa only [Real.norm_eq_abs] using hB y)
  have hpart (n) : Continuous (spacePartial j (φ n)) :=
    ((hd n).continuous_fderiv (by simp)).clm_apply continuous_const
  have hA := tendsto_weighted_swap (g := fun n => spacePartial j (φ n) ∘ S)
    (hb.mul_prod hU) (ha.comp hS) (fun n => (hpart n).measurable.comp hS)
    (fun n z => (hC n (S z)).2) (hl.mono fun _ hz => hz.2)
  have hR := tendsto_weighted_swap (g := fun n => φ n ∘ S)
    (hH.mul_prod hU) (hr.comp hS) (fun n => (hd n).continuous.measurable.comp hS)
    (fun n z => (hC n (S z)).1) (hl.mono fun _ hz => hz.1)
  dsimp only [Function.comp_apply, S] at hA hR
  simp_rw [mul_assoc, integral_const_mul] at hA hR
  apply tendsto_nhds_unique hA
  refine hR.neg.congr' (Eventually.of_forall fun n => ?_)
  rw [← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  simp_rw [mul_left_comm (H _) (U y), mul_left_comm (b _) (U y), integral_const_mul]
  rw [h.shift (hd n) (hp n) y, mul_neg]

/-- For any measure supported on a single time slice, spatial
mollification gives the approximants for the weighted convolution
identity. The extra integration variable supplies absolute continuity
of the relative positions, even for singular particle marginals. -/
theorem SpatialSobolev.sliceApproximation {r : ℝ → Cell d → ℝ}
    {P : ℝ → InteractionFields (Cell d) d} {q M : ℝ}
    (h : SpatialSobolev (r q) (P q) M) (ht : ∀ᵐ z ∂μ, z.1 = q)
    (j : Fin d) (i : Fin N) :
    ∃ φ : ℕ → ℝ × Cell d → ℝ, (∀ n, ContDiff ℝ ∞ (φ n)) ∧ (∀ n, SpacePeriodic (φ n)) ∧
      (∃ C : ℝ, ∀ n z, ‖φ n z‖ ≤ C ∧ ‖spacePartial j (φ n) z‖ ≤ C) ∧
      ∀ᵐ z ∂μ.prod (torusVolume d),
        Tendsto (fun n => φ n (z.1.1, z.1.2 i - z.2)) atTop (𝓝 (r z.1.1 (z.1.2 i - z.2))) ∧
        Tendsto (fun n => spacePartial j (φ n) (z.1.1, z.1.2 i - z.2)) atTop
          (𝓝 ((P z.1.1).grad j (z.1.2 i - z.2))) := by
  let φ := fun n => smoothSeq volume (r q) n ∘ (Prod.snd : ℝ × Cell d → Cell d)
  have hf := h.density.local
  have hd (n) := smoothSeq_smooth hf n
  have hpart (n) (z : ℝ × Cell d) :
      spacePartial j (φ n) z = smoothSeq volume ((P q).grad j) n z.2 := by
    unfold spacePartial φ
    rw [fderiv_comp z ((hd n).differentiable (by simp) z.2) differentiableAt_snd,
      fderiv_snd, ContinuousLinearMap.comp_apply]
    exact (h.weak.1 j).smoothSeq hf n z.2
  refine ⟨φ, fun n => (hd n).comp contDiff_snd, ?_, ⟨sobolevGradientBound d M, ?_⟩, ?_⟩
  · intro n a z
    exact smoothSeq_periodic (h.density.periodic a) n z.2
  · intro n z
    rw [hpart]
    have hC := sobolevGradientBound_nonneg d M
    exact ⟨smoothSeq_bound_of_ae hC (h.density.essential_bound h.grad h.weak.1) n z.2,
      smoothSeq_bound_of_ae hC (h.gradient j) n z.2⟩
  · have hrel : Measure.QuasiMeasurePreserving (fun z => z.1.2 i - z.2)
        (μ.prod (torusVolume d)) volume := by
      refine QuasiMeasurePreserving.prod_of_right (by fun_prop) (ae_of_all _ fun z => ?_)
      exact (Measure.measurePreserving_sub_left volume (z.2 i)).quasiMeasurePreserving.mono_left
        Measure.absolutelyContinuous_restrict
    have hlim := hrel.ae ((smoothSeq_ae hf).and (smoothSeq_ae (h.grad j).local))
    filter_upwards [hlim, Measure.quasiMeasurePreserving_fst.ae ht] with z hz hzq
    change z.1.1 = q at hzq
    simp only [hzq, hpart]
    exact hz

end JabinWang
