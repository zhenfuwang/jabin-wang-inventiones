import JabinWang.JFA.DerivativeLimit

/-!
# Pairing the derivative with a measurable direction field

A basis expansion only enters the proof of convergence. The final
inequalities use the exact dual norm, without a dimension factor.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open JabinWang.Existence
open scoped Topology

variable {Y I : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] {ν m : Measure Y}
    {S O : Set Y} {L A : ℝ} {p : Y → ℝ} {u : I → Y → ℝ} {l : Filter I}
    {v W : Y → Y}

theorem Regular.directional (h : Regular m W L A p) (hv : Measurable v) (hb : ∀ x, ‖v x‖ ≤ 1)
    (ν : Measure Y) : MemLp (fun x => fderiv ℝ p x (v x)) ⊤ ν := by
  have hm : Measurable (fun x => fderiv ℝ p x (v x)) :=
    (continuous_fst.clm_apply continuous_snd).measurable.comp ((measurable_fderiv ℝ p).prodMk hv)
  exact memLp_top_of_bound hm.aestronglyMeasurable L (ae_of_all _ fun x =>
    (h.direction_bound x _).trans (mul_le_of_le_one_right h.positive (hb x)))

theorem weak_direction [IsFiniteMeasure ν] (hu : ∀ i, Regular m W L A (u i))
    (hp : Regular m W L A p) (hv : Measurable v) (hb : ∀ x, ‖v x‖ ≤ 1)
    (h : ∀ a, Weak ν l (fun i x => fderiv ℝ (u i) x a) (fun x => fderiv ℝ p x a)) :
    Weak ν l (fun i x => fderiv ℝ (u i) x (v x)) (fun x => fderiv ℝ p x (v x)) := by
  intro g hg
  let b := Module.finBasis ℝ Y
  let c (j) := LinearMap.toContinuousLinearMap (b.coord j)
  let w (j) (x) := c j (v x) * g x
  have hw j : MemLp (w j) ⊤ ν := by
    have hc : MemLp (fun x => c j (v x)) ⊤ ν := memLp_top_of_bound
      ((c j).measurable.comp hv).aestronglyMeasurable ‖c j‖ (ae_of_all _ fun x =>
        ((c j).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (hb x)))
    exact hg.mul' hc
  have he (f : Y → ℝ) (hf : Regular m W L A f) :
      (∫ x, fderiv ℝ f x (v x) * g x ∂ν) =
        ∑ j, ∫ x, fderiv ℝ f x (b j) * w j x ∂ν := by
    have hi j : Integrable (fun x => fderiv ℝ f x (b j) * w j x) ν :=
      (Integrable.of_bound (derivative_measurable f (b j)).aestronglyMeasurable
        (L * ‖b j‖) (ae_of_all _ fun x => hf.direction_bound x _)).mul_of_top_left (hw j)
    rw [← integral_finset_sum _ fun j _ => hi j]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    conv_lhs => rw [← b.sum_repr (v x),map_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul,smul_eq_mul]
    change _ = fderiv ℝ f x (b j) * (b.repr (v x) j * g x)
    ring
  simp_rw [fun i => he _ (hu i),he p hp]
  exact tendsto_finset_sum _ fun j _ => h (b j) _ (hw j)

structure LocalWeak (m : Measure Y) (l : Filter I) (u : I → Y → ℝ) (p : Y → ℝ) : Prop where
  density : ∀ S : Set Y, MeasurableSet S → Bornology.IsBounded S → Weak (m.restrict S) l u p
  derivative : ∀ S : Set Y, MeasurableSet S → Bornology.IsBounded S →
    ∀ v : Y → Y, Measurable v → (∀ x, ‖v x‖ ≤ 1) →
      Weak (m.restrict S) l (fun i x => fderiv ℝ (u i) x (v x)) (fun x => fderiv ℝ p x (v x))

theorem StrongLimit.local_weak [ν.IsAddHaarMeasure] [IsLocallyFiniteMeasure m]
    (h : StrongLimit m u l p) (hu : ∀ i, Regular m W L A (u i)) (hp : Regular m W L A p)
    (ho : m = ν.restrict O) (hm : MeasurableSet O) : LocalWeak m l u p := by
  constructor
  · intro S hs hb
    rw [ho,Measure.restrict_restrict hs]
    refine weak_on_bounded (hs.inter hm) (hb.subset inter_subset_left)
      (fun i => (hu i).measurable) hp.measurable
      (C := A) (fun i x => ?_) (fun x => ?_) fun ψ hd hc =>
        h.compact_pair (fun i => (hu i).continuous) hp.continuous hd.continuous hc
    · rw [Real.norm_of_nonneg ((hu i).nonneg x)]
      exact (hu i).bounded x
    · rw [Real.norm_of_nonneg (hp.nonneg x)]
      exact hp.bounded x
  · intro S hs hb v hv h1
    haveI : IsFiniteMeasure (m.restrict S) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
    exact weak_direction hu hp hv h1 (h.local_derivative hu hp ho hm hs hb)


end
end JabinWang.JFA.Split
