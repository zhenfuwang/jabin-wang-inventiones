import JabinWang.JFA.SiteLimit

/-!
# Testing the kinetic law with the regularized log tensor

The full identity is a sum of one-site identities. All endpoints and
all time integrals are taken for the same weak density path.
-/

namespace JabinWang.JFA
open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology
noncomputable section

variable {ι Y V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y]
  [FiniteDimensional ℝ Y] [BorelSpace Y] {d : ℕ}
  {m : Measure Y} [SigmaFinite m] {μ : Measure (Phase V)} [SigmaFinite μ]
  {T t σ τ B M C : ℝ} {e : OrthonormalBasis (Fin d) ℝ V} {X : Coordinates ι Y V}
  {p : ℝ → Y → ℝ} {b U : ℝ → Y → ι → V}
  {q : ℝ → Phase V → ℝ} {S a : ℝ → Phase V → V}
  {Q : ℕ → Point V → ℝ} {D : ℕ → Point V → V}

omit [FiniteDimensional ℝ V] [BorelSpace V] [FiniteDimensional ℝ Y] [BorelSpace Y]
    [SigmaFinite m] [SigmaFinite μ] in
theorem sum_pairings (hx : Projects X m μ) (hp : Density m (p t))
    (hq : Density μ (q t)) (hb : ∀ z, q t z ≤ C) (n : ℕ) :
    (∑ i, pairing m p (logTest n (Function.uncurry q) ∘ X.view i) t) =
      logMean m (p t) (joint X.site (regular q n) t) := by
  haveI : IsProbabilityMeasure (laws m p t) := hp.probability
  have hi (i : ι) : Integrable (fun y => Real.log (raised n (q t) (X.site y i))) (laws m p t) := by
    have hm : Measurable (fun y => raised n (q t) (X.site y i)) :=
      (hq.measurable.add_const _).comp (hx i).measurable
    refine (integrable_const (max |Real.log (level n)| |Real.log (C + 1)|)).mono'
      hm.log.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    exact abs_le_max_abs_abs
      (Real.log_le_log (level_pos n) (le_add_of_nonneg_left (hq.nonneg _)))
      (Real.log_le_log (raised_pos hq n _) (add_le_add (hb _) (level_le_one _)))
  unfold logMean joint regular
  simp_rw [log_siteProd (raised_pos hq n)]
  exact (integral_finset_sum _ (fun i _ => hi i)).symm

/-- Derivation of the bounded tests from the full compact distributional
identities and approximation of the reference alone. -/
theorem Approximation.testsOn {R : Boundary Y} (h : Approximation μ e a q S σ T B Q D)
    (hx : Projects X m μ) (hq : ∀ s ∈ Icc 0 T, Density μ (q s))
    (hu : ∀ s ∈ Icc 0 T, ∀ z, q s z ≤ C)
    (ha : Measurable (Function.uncurry a))
    (hkin : KineticLaw X m p b U τ T R) (hd : Dissipates m p U τ T)
    (hQ : ∀ i j, R.Glued (Q j ∘ X.view i))
    (hT : 0 ≤ T) (hσ : σ = 0 ∨ 0 < τ)
    (hb : ∀ s ∈ Icc 0 T, ∀ y i, ‖driftGap X.site b a s y i‖ ≤ M) :
    LogTests m X.site p q U (driftGap X.site b a) S τ σ T := by
  let A := driftGap X.site b a
  let H n := Function.uncurry (regularScore q S n)
  let F n i := localWork X A (H n) i
  let G n i := localCross X U (H n) τ σ i
  let L n i := logTest n (Function.uncurry q) ∘ X.view i
  have hi t (ht : t ∈ Icc 0 T) n i := h.at_site hx hq ha hkin hd hσ hb hQ ht n i
  have hf t (ht : t ∈ Icc 0 T) n : Integrable (fun w => ∑ i, F n i w) (flow m p t) :=
    integrable_finset_sum _ fun i _ => (hi t ht n i).1
  have hg t (ht : t ∈ Icc 0 T) n : Integrable (fun w => ∑ i, G n i w) (flow m p t) :=
    integrable_finset_sum _ fun i _ => (hi t ht n i).2.1
  refine ⟨fun n => (hkin.path.path (hf T (right_mem_Icc.mpr hT) n) hT).time,
    fun n => hkin.path.path (hg T (right_mem_Icc.mpr hT) n) hT, ?_⟩
  intro n t ht
  have h0 := left_mem_Icc.mpr hT
  have hs (s : ℝ) (hs : s ∈ Icc 0 T) :
      (∑ i, pairing m p (L n i) s) = logMean m (p s) (joint X.site (regular q n) s) :=
    sum_pairings hx (hkin.path.density s hs) (hq s hs) (hu s hs) n
  have he : (∑ i, (pairing m p (L n i) t - pairing m p (L n i) 0)) =
      ∑ i, ((∫ w, F n i w ∂flow m p t) + (∫ w, G n i w ∂flow m p t)) :=
    Finset.sum_congr rfl fun i _ => (hi t ht n i).2.2
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,hs t ht,hs 0 h0,
    ← integral_finset_sum (f := F n) _ (fun i _ => (hi t ht n i).1),
    ← integral_finset_sum (f := G n) _ (fun i _ => (hi t ht n i).2.1),
    (hkin.path.restrict ht.2).integral (hf t ht n) ht.1,
    (hkin.path.restrict ht.2).integral (hg t ht n) ht.1] at he
  rw [add_assoc]
  exact sub_eq_iff_eq_add'.mp he

theorem Approximation.tests (h : Approximation μ e a q S σ T B Q D)
    (hx : Projects X m μ) (hq : ∀ s ∈ Icc 0 T, Density μ (q s))
    (hu : ∀ s ∈ Icc 0 T, ∀ z, q s z ≤ C)
    (ha : Measurable (Function.uncurry a))
    (hkin : KineticLaw X m p b U τ T) (hd : Dissipates m p U τ T)
    (hT : 0 ≤ T) (hσ : σ = 0 ∨ 0 < τ)
    (hb : ∀ s ∈ Icc 0 T, ∀ y i, ‖driftGap X.site b a s y i‖ ≤ M) :
    LogTests m X.site p q U (driftGap X.site b a) S τ σ T :=
  h.testsOn hx hq hu ha hkin hd (fun _ _ => Boundary.free_glued _) hT hσ hb

end
end JabinWang.JFA
