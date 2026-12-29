import JabinWang.JFA.RowDensity
import JabinWang.JFA.LocalChaos

/-!
# Particle data defined by likelihoods on the product probability

Such a family may single out a label or be symmetric. The entropy
and finite moment assumptions are verified in physical phase volume.
-/

namespace JabinWang.JFA.Examples
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section

structure RowFamily {Z : Type*} [MeasurableSpace Z] (m : Measure Z)
    (a : ∀ n : ℕ, (Fin n → Z) → ℝ) : Prop where
  density : ∀ n, Density (iid m n) (a n)
  bound : ∀ n, ∃ C, ∀ z, a n z ≤ C
  relative : Tendsto (fun n => particleKL m (a n) (fun _ => 1)) atTop (𝓝 0)

variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
    {m : Measure (Phase V)} [SigmaFinite m] {p : Phase V → ℝ}
    {r σ : ℝ} {a : ∀ n : ℕ, (Fin n → Phase V) → ℝ}

theorem RowFamily.initial (h : RowFamily (lawOfDensity m p) a)
    (hp : Density m p) (hf : Integrable (fun z => p z * Real.log (p z)) m)
    (hr : 0 < r) (hi : Integrable (phaseMoment r) (lawOfDensity m p)) (hσ : 0 ≤ σ) :
    InitialFamily m p (fun n => reweight p (a n)) (fun _ => σ) σ r := by
  have hd n : Density (lawOfDensity (iid m n) (productDensity n p)) (a n) := by
    rw [hp.tensor_law]
    exact h.density n
  refine ⟨hr,fun n _ => density_product (hp.tensor n) (hd n),
    fun n hn => entropy_product (hp.tensor n) (hp.tensor_entropy hf hn) (hd n) (h.bound n),
    ?_,fun _ _ => hσ,tendsto_const_nhds,?_⟩
  · intro n hn
    rw [reweight,measure_product (hp.tensor n) (hd n).measurable]
    obtain ⟨C,hC⟩ := h.bound n
    exact ((hd n).weighted _).mpr ((hp.tensor_moment hi hn).1.bdd_mul
      (hd n).measurable.aestronglyMeasurable
      ⟨C,fun z => (Real.norm_of_nonneg ((hd n).nonneg z)).le.trans (hC z)⟩)
  · exact h.relative.congr' (Eventually.of_forall fun n =>
      (reweight_relative hp (h.density n).measurable).symm)

section Probability
variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ] {g : Z → ℝ}

theorem rare_rows (hg : Density μ g) (hb : ∃ C, ∀ z, g z ≤ C) :
    RowFamily μ (rare g) := by
  refine ⟨rare_density hg,?_,rare_entropy hg (finite_of_bound hg hb)⟩
  obtain ⟨C,hC⟩ := hb
  intro n
  refine ⟨1 - chance n + chance n * C^n,fun z => ?_⟩
  have h : productDensity n g z ≤ ∏ _ : Fin n, C :=
    Finset.prod_le_prod (fun _ _ => hg.nonneg _) (fun _ _ => hC _)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by simpa using h) (chance_mem n).1)

theorem reweight_symmetric (p g : Z → ℝ) (n : ℕ) (m : Measure Z) :
    ExchangeableDensity m (reweight p (rare g n)) := by
  intro e
  exact (productDensity_exchangeable m p n e).mul (rare_symmetric m g n e)

end Probability
end
end JabinWang.JFA.Examples
