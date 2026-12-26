import JabinWang.SetwiseTests
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Tactic.Choose

/-!
# Recovering a density from limits of bounded tests

Limits on indicator functions give a finitely additive set function.
Uniform control on small sets makes the countable tails vanish. The
resulting probability measure is absolutely continuous, so its
Radon–Nikodym derivative represents the limiting law.
-/

namespace JabinWang
open MeasureTheory Filter Set
open scoped ENNReal Topology Function

variable {Ω ι : Type*} [MeasurableSpace Ω] {m : Measure Ω} [IsProbabilityMeasure m]
  {l : Filter ι} [l.NeBot] {p : ι → Ω → ℝ}

/-- The part of a countable union outside a growing finite subfamily
has vanishing reference measure. -/
private theorem tendsto_union_tail {S : ℕ → Set Ω} (hS : ∀ n, MeasurableSet (S n)) :
    Tendsto (fun F : Finset ℕ => m.real ((⋃ n, S n) \ ⋃ n ∈ F, S n)) atTop (𝓝 0) := by
  let T (F : Finset ℕ) := (⋃ n, S n) \ ⋃ n ∈ F, S n
  have ht (F) : MeasurableSet (T F) :=
    (MeasurableSet.iUnion hS).diff (F.measurableSet_biUnion fun n _ => hS n)
  have hanti : Antitone T := fun _ _ h =>
    diff_subset_diff_right (iUnion₂_mono' fun n hn => ⟨n, h hn, Subset.rfl⟩)
  have hempty : (⋂ F, T F) = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨n, hn⟩ := mem_iUnion.mp (mem_iInter.mp hx ∅).1
    exact (mem_iInter.mp hx {n}).2 (mem_iUnion₂.mpr ⟨n, by simp, hn⟩)
  have h := tendsto_measure_iInter_atTop (μ := m) (fun F => (ht F).nullMeasurableSet)
    hanti ⟨∅, measure_ne_top m _⟩
  rw [hempty, measure_empty] at h
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

/-- Countable additivity follows by comparing finite sums to the limit
on the union and controlling the remaining integral on a small set. -/
private theorem hasSum_limit_mass {a : Set Ω → ℝ}
    (hpos : ∀ i x, 0 ≤ p i x)
    (hmass : ∀ᶠ i in l, (∫ x, p i x ∂m) = 1)
    (ha : ∀ S, MeasurableSet S → Tendsto (fun i => ∫ x in S, p i x ∂m) l (𝓝 (a S)))
    (hu : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ S : Set Ω, MeasurableSet S →
      m.real S < δ → ∀ᶠ i in l, (∫ x in S, p i x ∂m) ≤ ε)
    {S : ℕ → Set Ω} (hS : ∀ n, MeasurableSet (S n)) (hd : Pairwise (Disjoint on S)) :
    HasSum (fun n => a (S n)) (a (⋃ n, S n)) := by
  let U := ⋃ n, S n
  let T (F : Finset ℕ) := U \ ⋃ n ∈ F, S n
  have hU : MeasurableSet U := MeasurableSet.iUnion hS
  have ht (F) : MeasurableSet (T F) := hU.diff (F.measurableSet_biUnion fun n _ => hS n)
  have htail (F : Finset ℕ) : a (T F) = a U - ∑ n ∈ F, a (S n) := by
    have hsum := tendsto_finset_sum F (fun n _ => ha (S n) (hS n))
    refine tendsto_nhds_unique (ha _ (ht F)) (((ha U hU).sub hsum).congr' ?_)
    filter_upwards [hmass] with i hi
    have hp := integrable_of_integral_eq_one hi
    have hsub : (⋃ n ∈ F, S n) ⊆ U := iUnion₂_subset fun n _ => subset_iUnion S n
    unfold T
    rw [integral_diff (F.measurableSet_biUnion fun n _ => hS n) hp.integrableOn hsub,
      integral_biUnion_finset F (fun n _ => hS n) (hd.set_pairwise _) (fun _ _ => hp.integrableOn)]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hsmall⟩ := hu (ε / 2) (half_pos hε)
  filter_upwards [(tendsto_union_tail (m := m) hS).eventually (gt_mem_nhds hδ)] with F hF
  have hnonneg : 0 ≤ a (T F) :=
    ge_of_tendsto' (ha _ (ht F)) (fun i => integral_nonneg (hpos i))
  change dist (∑ n ∈ F, a (S n)) (a U) < ε
  rw [dist_comm, Real.dist_eq, ← htail F, abs_of_nonneg hnonneg]
  exact (le_of_tendsto (ha _ (ht F)) (hsmall _ (ht F) hF)).trans_lt (half_lt_self hε)

/-- Setwise limits of absolutely continuous probability laws with uniform
small-set control are represented by a density. -/
theorem exists_density_of_indicator_limits
    (hpos : ∀ i x, 0 ≤ p i x)
    (hmass : ∀ᶠ i in l, (∫ x, p i x ∂m) = 1)
    (hlim : ∀ S : Set Ω, MeasurableSet S →
      ∃ a : ℝ, Tendsto (fun i => ∫ x in S, p i x ∂m) l (𝓝 a))
    (hu : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ S : Set Ω, MeasurableSet S →
      m.real S < δ → ∀ᶠ i in l, (∫ x in S, p i x ∂m) ≤ ε) :
    ∃ q : Ω → ℝ, Measurable q ∧ (∀ x, 0 ≤ q x) ∧ (∫ x, q x ∂m) = 1 ∧
      ∀ S : Set Ω, MeasurableSet S →
        Tendsto (fun i => ∫ x in S, p i x ∂m) l (𝓝 (∫ x in S, q x ∂m)) := by
  choose! a ha using hlim
  have hnonneg (S) (hS : MeasurableSet S) : 0 ≤ a S :=
    ge_of_tendsto' (ha S hS) fun i => integral_nonneg (hpos i)
  have hzero (S) (hS : MeasurableSet S) (hz : m S = 0) : a S = 0 :=
    tendsto_nhds_unique (ha S hS) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun i => (setIntegral_measure_zero (p i) hz).symm))
  have hone : a univ = 1 := by
    refine tendsto_nhds_unique (ha _ MeasurableSet.univ) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hmass] with i hi
    rw [setIntegral_univ, hi]
  let M (S : Set Ω) (_ : MeasurableSet S) := ENNReal.ofReal (a S)
  have h₀ : M ∅ MeasurableSet.empty = 0 := by
    unfold M
    rw [hzero _ MeasurableSet.empty (measure_empty), ENNReal.ofReal_zero]
  have hσ : ∀ ⦃S : ℕ → Set Ω⦄ (hS : ∀ n, MeasurableSet (S n)), Pairwise (Disjoint on S) →
      M (⋃ n, S n) (MeasurableSet.iUnion hS) = ∑' n, M (S n) (hS n) := by
    intro S hS hd
    have h := hasSum_limit_mass hpos hmass ha hu hS hd
    exact (congrArg ENNReal.ofReal h.tsum_eq.symm).trans
      (ENNReal.ofReal_tsum_of_nonneg (fun n => hnonneg _ (hS n)) h.summable)
  let μ := Measure.ofMeasurable M h₀ hσ
  have hμ (S) (hS : MeasurableSet S) : μ S = ENNReal.ofReal (a S) :=
    Measure.ofMeasurable_apply S hS
  haveI : IsProbabilityMeasure μ := ⟨by rw [hμ univ MeasurableSet.univ, hone, ENNReal.ofReal_one]⟩
  have hac : μ ≪ m := by
    refine Measure.AbsolutelyContinuous.mk fun S hS hz => ?_
    rw [hμ S hS, hzero S hS hz, ENNReal.ofReal_zero]
  let q (x : Ω) := (μ.rnDeriv m x).toReal
  have hq (S) (hS : MeasurableSet S) : (∫ x in S, q x ∂m) = a S := by
    have h := setIntegral_rnDeriv_smul (f := fun _ => (1 : ℝ)) hac hS
    simpa only [smul_eq_mul, mul_one, setIntegral_const, measureReal_def, hμ S hS,
      ENNReal.toReal_ofReal (hnonneg S hS)] using h
  refine ⟨q, (Measure.measurable_rnDeriv μ m).ennreal_toReal, fun _ => ENNReal.toReal_nonneg,
    ?_, fun S hS => ?_⟩
  · simpa [hone] using hq univ MeasurableSet.univ
  · rw [hq S hS]
    exact ha S hS

omit [l.NeBot] [IsProbabilityMeasure m] in
private theorem indicator_limits_of_bounded_limits
    (hlim : ∀ φ : Ω → ℝ, Measurable φ → (∃ C, ∀ x, |φ x| ≤ C) →
      ∃ a : ℝ, Tendsto (fun i => ∫ x, p i x * φ x ∂m) l (𝓝 a))
    (S : Set Ω) (hS : MeasurableSet S) :
    ∃ a : ℝ, Tendsto (fun i => ∫ x in S, p i x ∂m) l (𝓝 a) := by
  let φ := S.indicator (fun _ => (1 : ℝ))
  have hb (x) : |φ x| ≤ 1 := by
    by_cases hx : x ∈ S <;> simp [φ, hx]
  obtain ⟨a, ha⟩ := hlim φ (measurable_const.indicator hS) ⟨1, hb⟩
  refine ⟨a, ha.congr' (Eventually.of_forall fun i => ?_)⟩
  dsimp only
  rw [← integral_indicator hS]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ S <;> simp [φ, hx]

/-- A limit of pairings with bounded measurable tests comes from a
probability density when the approximating laws give uniformly small
mass to sets of small reference measure. -/
theorem exists_setwise_density (hpos : ∀ i x, 0 ≤ p i x) (_hm : ∀ i, Measurable (p i))
    (hmass : ∀ᶠ i in l, (∫ x, p i x ∂m) = 1)
    (hlim : ∀ φ : Ω → ℝ, Measurable φ → (∃ C, ∀ x, |φ x| ≤ C) →
      ∃ a : ℝ, Tendsto (fun i => ∫ x, p i x * φ x ∂m) l (𝓝 a))
    (hu : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ S : Set Ω, MeasurableSet S →
      m.real S < δ → ∀ᶠ i in l, (∫ x in S, p i x ∂m) ≤ ε) :
    ∃ q : Ω → ℝ, Measurable q ∧ (∀ x, 0 ≤ q x) ∧ (∫ x, q x ∂m) = 1 ∧
      ∀ φ : Ω → ℝ, Measurable φ → (∃ C, ∀ x, |φ x| ≤ C) →
        Tendsto (fun i => ∫ x, p i x * φ x ∂m) l (𝓝 (∫ x, q x * φ x ∂m)) := by
  obtain ⟨q, hm, hq, hmq, hs⟩ := exists_density_of_indicator_limits hpos hmass
    (indicator_limits_of_bounded_limits hlim) hu
  exact ⟨q, hm, hq, hmq, tendsto_of_setwise hpos hmass hq hmq hs⟩

end JabinWang
