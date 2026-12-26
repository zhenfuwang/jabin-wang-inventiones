import JabinWang.WeightedSmoothing
import JabinWang.TorusTests
import JabinWang.EnvelopeMoments
import JabinWang.ExponentialMoment

/-!
# Periodic fields with linear growth of their Lᵖ norms

A fixed tilt works for almost every time slice. Fubini gives integrability
over the product of a bounded time interval and the unit cell. Integer
translates of finitely many cells then cover a neighborhood of each point
in the ambient space used for convolution.
-/

namespace JabinWang
open MeasureTheory Set
open scoped Topology ENNReal

/-- Linear growth of integer moments in norm gives a quantitative
exponential estimate on any probability space. -/
theorem LpGrowth.integrable_exp_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {g : X → ℝ} {B c : ℝ}
    (hlp : LpGrowth μ g B) (hm : Measurable g) (hg : ∀ x, 0 ≤ g x)
    (hB : 0 ≤ B) (hc : 0 ≤ c) (hr : c * (Real.exp 1 * B) < 1) :
    Integrable (fun x => Real.exp (c * g x)) μ ∧
      (∫ x, Real.exp (c * g x) ∂μ) ≤ (1 - c * (Real.exp 1 * B))⁻¹ := by
  refine integrable_exp_and_integral_le_of_moments (f := fun x => c * g x)
    (measurable_const.mul hm) (fun x => mul_nonneg hc (hg x)) (by positivity) hr ?_ ?_
  · intro k
    simp only [mul_pow]
    exact (hlp.integrable_pow hg k).const_mul _
  · intro k
    rw [div_le_iff₀ (Nat.cast_pos.mpr k.factorial_pos : (0 : ℝ) < k.factorial)]
    simp only [mul_pow c, integral_const_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hlp.integral_pow_le hg hB k) (pow_nonneg hc _)

variable {d : ℕ} {f : ℝ × Cell d → ℝ}

/-- Integrability over each bounded time interval and one half-open cell
extends to local integrability of the periodic lift. -/
theorem SpacePeriodic.locallyIntegrable (hper : SpacePeriodic f)
    (hi : ∀ a b : ℝ, Integrable f ((volume.restrict (Icc a b)).prod (torusVolume d))) :
    LocallyIntegrable f (cellTimeVolume d) := by
  intro z
  let I := Icc (z.1 - 1) (z.1 + 1)
  let l := fun j => z.2 j - 1
  let u := fun j => z.2 j + 1
  let S := I ×ˢ univ.pi (fun _ : Fin d => Ico (0 : ℝ) 1)
  let shift := fun a : Fin d → ℤ => ((0 : ℝ), fun j => (a j : ℝ))
  let T := fun a => (· + shift a) '' S
  have hS : IntegrableOn f S (cellTimeVolume d) := by
    have h := hi (z.1 - 1) (z.1 + 1)
    rw [torusVolume, Measure.prod_restrict] at h
    exact h
  have hT (a) : IntegrableOn f (T a) (cellTimeVolume d) := by
    have he : MeasurableEmbedding (· + shift a) :=
      (Homeomorph.addRight (shift a)).isClosedEmbedding.measurableEmbedding
    have ht := (measurePreserving_add_right (cellTimeVolume d) (shift a)).restrict_image_emb he S
    apply (ht.integrable_comp_emb he).mp
    have heq : f ∘ (· + shift a) = f := funext (hper a)
    rw [heq]
    exact hS
  let A := univ.pi (fun j => Icc ⌊l j⌋ ⌊u j⌋)
  have hA : A.Finite := Set.Finite.pi fun _ => Set.finite_Icc _ _
  have hu : IntegrableOn f (⋃ a ∈ A, T a) (cellTimeVolume d) :=
    (integrableOn_finite_biUnion hA).mpr fun a _ => hT a
  have hI : I ∈ 𝓝 z.1 := Icc_mem_nhds (sub_lt_self _ zero_lt_one) (lt_add_one _)
  have hbox : Icc l u ∈ 𝓝 z.2 :=
    pi_Icc_mem_nhds (fun _ => sub_lt_self _ zero_lt_one) (fun _ => lt_add_one _)
  refine ⟨I ×ˢ Icc l u, prod_mem_nhds hI hbox, hu.mono_set ?_⟩
  intro y hy
  let a := fun j => ⌊y.2 j⌋
  have ha : a ∈ A := fun j _ =>
    ⟨Int.floor_mono (hy.2.1 j), Int.floor_mono (hy.2.2 j)⟩
  refine mem_iUnion₂.mpr ⟨a, ha, y - shift a, ?_, sub_add_cancel _ _⟩
  refine ⟨?_, fun j _ => ⟨Int.fract_nonneg (y.2 j), Int.fract_lt_one (y.2 j)⟩⟩
  simpa only [shift, Prod.fst_sub, sub_zero] using hy.1

/-- A uniform linear Lᵖ bound on almost every time slice supplies the
local exponential moment needed for weighted smoothing on the torus. -/
theorem HasLocalExpMoment.of_periodic_lpGrowth {B : ℝ}
    (hm : Measurable f) (hper : SpacePeriodic f) (hB : 0 ≤ B)
    (hlp : ∀ᵐ s ∂volume, LpGrowth (torusVolume d) (fun x => |f (s, x)|) B) :
    HasLocalExpMoment f := by
  obtain ⟨c, hc, hr⟩ := exists_pos_mul_lt (zero_lt_one : (0 : ℝ) < 1) (Real.exp 1 * B)
  rw [mul_comm] at hr
  let F := fun z => Real.exp (c * |f z|)
  let C := (1 - c * (Real.exp 1 * B))⁻¹
  have hFm : Measurable F := (measurable_const.mul (continuous_abs.measurable.comp hm)).exp
  have hFp : SpacePeriodic F := by
    intro a z
    unfold F
    rw [hper a z]
  have hs : ∀ᵐ s ∂volume, Integrable (fun x => F (s, x)) (torusVolume d) ∧
      (∫ x, F (s, x) ∂torusVolume d) ≤ C := by
    filter_upwards [hlp] with s h
    exact h.integrable_exp_le (continuous_abs.measurable.comp (hm.comp measurable_prodMk_left))
      (fun _ => abs_nonneg _) hB hc.le hr
  refine ⟨hm, c, hc, hFp.locallyIntegrable ?_⟩
  intro a b
  have hmeas : AEStronglyMeasurable F ((volume.restrict (Icc a b)).prod (torusVolume d)) :=
    hFm.aestronglyMeasurable
  refine (integrable_prod_iff hmeas).mpr ⟨ae_restrict_of_ae (hs.mono fun _ h => h.1), ?_⟩
  refine (integrable_const C).mono' hmeas.norm.integral_prod_right' ?_
  filter_upwards [ae_restrict_of_ae hs] with s h
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simpa only [F, Real.norm_of_nonneg (Real.exp_pos _).le] using h.2

/-- A single envelope on the unit cell may control several derivative
components. Only the field being extended needs to be periodic. -/
theorem HasLocalExpMoment.of_periodic_lpGrowth_of_le {B : ℝ} {g : ℝ → Cell d → ℝ}
    (hm : Measurable f) (hper : SpacePeriodic f) (hB : 0 ≤ B)
    (hlp : ∀ᵐ s ∂volume, LpGrowth (torusVolume d) (g s) B)
    (hdom : ∀ᵐ s ∂volume, ∀ᵐ x ∂torusVolume d, |f (s, x)| ≤ g s x) :
    HasLocalExpMoment f := by
  apply HasLocalExpMoment.of_periodic_lpGrowth hm hper hB
  filter_upwards [hlp, hdom] with s hs hd
  have h : ∀ᵐ x ∂torusVolume d, ‖|f (s, x)|‖ ≤ g s x := by
    simpa only [Real.norm_eq_abs, abs_abs] using hd
  have hm' : Measurable (fun x => |f (s, x)|) :=
    continuous_abs.measurable.comp (hm.comp measurable_prodMk_left)
  intro n hn
  obtain ⟨hmn, hnorm⟩ := hs n hn
  exact ⟨hmn.mono' hm'.aestronglyMeasurable h,
    (ENNReal.toReal_mono hmn.eLpNorm_ne_top (eLpNorm_mono_ae_real h)).trans hnorm⟩

end JabinWang
