import JabinWang.PeriodicParts

/-!
# Moving a torus convolution onto a periodic test

Fubini and cell translations transfer convolution by a bounded potential
to the test. A weak derivative of the density can then be moved onto the
translated test without differentiating the potential.
-/

namespace JabinWang
open MeasureTheory Set

variable {d : ℕ} {k f ψ : Cell d → ℝ} {M K : ℝ}

private theorem shift_sub_integrable (hf : CellLp f M) (y : Cell d) :
    Integrable (fun x => f (x - y)) (torusVolume d) := by
  let S := univ.pi fun _ : Fin d => Ico (0 : ℝ) 1
  have he : MeasurableEmbedding (· - y) :=
    (Homeomorph.subRight y).isClosedEmbedding.measurableEmbedding
  apply ((measurePreserving_sub_right volume y).integrableOn_image he (f := f) (s := S)).mp
  have hc : IsCompact ((· - y) '' (Icc (0 : Cell d) 1)) :=
    isCompact_Icc.image (continuous_id.sub continuous_const)
  exact (hf.local.integrableOn_isCompact hc).mono_set (image_mono fun x hx =>
    ⟨fun j => (hx j (mem_univ _)).1, fun j => (hx j (mem_univ _)).2.le⟩)

private theorem conv_product (hf : CellLp f M) (hk : Measurable k) (hb : ∀ y, |k y| ≤ K) :
    Integrable (fun z : Cell d × Cell d => k z.2 * f (z.1 - z.2))
      ((torusVolume d).prod (torusVolume d)) := by
  have hu : Integrable (fun z : Cell d × Cell d => f (z.1 - z.2))
      ((torusVolume d).prod (torusVolume d)) := by
    refine (integrable_prod_iff'
      (hf.measurable.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable).mpr
        ⟨ae_of_all _ (shift_sub_integrable hf), ?_⟩
    refine (integrable_const (∫ x, ‖f x‖ ∂torusVolume d)).congr (ae_of_all _ fun y => ?_)
    have hp (a : Fin d → ℤ) : Function.Periodic (fun x => ‖f x‖) (fun j => (a j : ℝ)) :=
      fun x => congrArg norm (hf.periodic a x)
    simpa only [sub_eq_add_neg] using (integral_cell_shift hp (-y)).symm
  exact hu.bdd_mul (hk.comp measurable_snd).aestronglyMeasurable ⟨K, fun z => hb z.2⟩

theorem CellLp.conv_integrable (hf : CellLp f M) (hk : Measurable k) (hb : ∀ y, |k y| ≤ K) :
    Integrable (fun x => ∫ y, k y * f (x - y) ∂torusVolume d) (torusVolume d) :=
  (conv_product hf hk hb).integral_prod_left

private theorem adjoint_product (hf : CellLp f M) (hk : Measurable k) (hb : ∀ y, |k y| ≤ K)
    (hψ : PeriodicTest ψ) :
    Integrable (fun z : Cell d × Cell d => f z.1 * (k z.2 * ψ (z.1 + z.2)))
      ((torusVolume d).prod (torusVolume d)) := by
  have hi : Integrable k (torusVolume d) :=
    Integrable.of_bound hk.aestronglyMeasurable K (ae_of_all _ hb)
  obtain ⟨B, hB⟩ := hψ.bounded
  have hj := (hf.first.1.mul_prod hi).bdd_mul
    (hψ.1.continuous.measurable.comp (measurable_fst.add measurable_snd)).aestronglyMeasurable
    ⟨B, fun _ => hB _⟩
  exact hj.congr (ae_of_all _ fun z => by dsimp only [Function.comp_apply]; ring)

theorem CellLp.adjoint_integrable (hf : CellLp f M) (hk : Measurable k) (hb : ∀ y, |k y| ≤ K)
    (hψ : PeriodicTest ψ) :
    Integrable (fun x => f x * (∫ y, k y * ψ (x + y) ∂torusVolume d)) (torusVolume d) := by
  simp_rw [← integral_const_mul]
  exact (adjoint_product hf hk hb hψ).integral_prod_left

private theorem adjoint_eval (hf : CellLp f M) (hk : Measurable k) (hb : ∀ y, |k y| ≤ K)
    (hψ : PeriodicTest ψ) :
    (∫ x, f x * (∫ y, k y * ψ (x + y) ∂torusVolume d) ∂torusVolume d) =
    ∫ y, k y * (∫ x, f x * ψ (x + y) ∂torusVolume d) ∂torusVolume d := by
  simp_rw [← integral_const_mul]
  refine (integral_integral_swap (adjoint_product hf hk hb hψ)).trans ?_
  exact integral_congr_ae (ae_of_all _ fun y =>
    integral_congr_ae (ae_of_all _ fun x => by dsimp only; ring))

/-- Testing a convolution against a smooth scalar function. -/
theorem CellLp.conv_pair (hf : CellLp f M) (hk : Measurable k) (hb : ∀ y, |k y| ≤ K)
    (hψ : PeriodicTest ψ) :
    (∫ x, (∫ y, k y * f (x - y) ∂torusVolume d) * ψ x ∂torusVolume d) =
      ∫ x, f x * (∫ y, k y * ψ (x + y) ∂torusVolume d) ∂torusVolume d := by
  have hi : Integrable (fun z : Cell d × Cell d => k z.2 * f (z.1 - z.2) * ψ z.1)
      ((torusVolume d).prod (torusVolume d)) := by
    obtain ⟨B, hB⟩ := hψ.bounded
    have hu := (conv_product hf hk hb).bdd_mul
      (hψ.1.continuous.measurable.comp measurable_fst).aestronglyMeasurable
      ⟨B, fun _ => hB _⟩
    exact hu.congr (ae_of_all _ fun _ => mul_comm _ _)
  rw [adjoint_eval hf hk hb hψ]
  simp_rw [← integral_mul_const]
  refine (integral_integral_swap hi).trans (integral_congr_ae (ae_of_all _ fun y => ?_))
  have hp (a : Fin d → ℤ) :
      Function.Periodic (fun x => k y * f (x - y) * ψ x) (fun j => (a j : ℝ)) := by
    intro x
    simp only [add_sub_right_comm, hf.periodic a (x - y), hψ.2 a x]
  simpa only [add_sub_cancel_right, mul_assoc, integral_const_mul] using (integral_cell_shift hp y).symm

/-- The derivative of the Sobolev factor can also be transferred. -/
theorem SpatialSobolev.conv_grad_pair {D : InteractionFields (Cell d) d}
    (h : SpatialSobolev f D M) (hk : Measurable k) (hb : ∀ y, |k y| ≤ K)
    (j : Fin d) (hψ : PeriodicTest ψ) :
    (∫ x, (∫ y, k y * D.grad j (x - y) ∂torusVolume d) * ψ x ∂torusVolume d) =
      -(∫ x, f x * (∫ y, k y * cellPartial j ψ (x + y) ∂torusVolume d) ∂torusVolume d) := by
  rw [(h.grad j).conv_pair hk hb hψ, adjoint_eval (h.grad j) hk hb hψ,
    adjoint_eval h.density hk hb (hψ.partial j), ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [weak_partial_cell h.density (h.grad j) (h.weak.1 j) (hψ.shift y), cellPartial_shift, mul_neg]

end JabinWang
