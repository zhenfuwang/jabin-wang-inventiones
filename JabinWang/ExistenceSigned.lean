import JabinWang.ExistenceCompact

/-!
# Limits of signed derivative densities
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {l : Filter ι} {U : Ultrafilter ι} {p f g : ι → Ω → ℝ} {B : ℝ}

theorem SmallSets.mono (hs : SmallSets μ l p) (hi : ∀ i, Integrable (p i) μ)
    (hf : ∀ i, Integrable (f i) μ) (hle : ∀ i x, f i x ≤ p i x) : SmallSets μ l f := by
  intro ε hε
  obtain ⟨δ, hδ, hu⟩ := hs ε hε
  refine ⟨δ, hδ, fun S hS hsmall => ?_⟩
  filter_upwards [hu S hS hsmall] with i h
  exact (integral_mono (hf i).integrableOn (hi i).integrableOn (hle i)).trans h

theorem Weak.sub {q r : Ω → ℝ} (h : Weak μ l f q) (h' : Weak μ l g r)
    (hf : ∀ i, Integrable (f i) μ) (hg : ∀ i, Integrable (g i) μ)
    (hq : Integrable q μ) (hr : Integrable r μ) :
    Weak μ l (fun i x => f i x - g i x) (fun x => q x - r x) := by
  intro φ hφ
  simp only [sub_mul]
  erw [integral_sub (hq.mul_of_top_left hφ) (hr.mul_of_top_left hφ)]
  refine ((h φ hφ).sub (h' φ hφ)).congr' (Eventually.of_forall fun i => ?_)
  exact (integral_sub ((hf i).mul_of_top_left hφ) ((hg i).mul_of_top_left hφ)).symm

theorem weak_signed [IsFiniteMeasure μ] (hm : ∀ i, Measurable (p i))
    (hi : ∀ i, Integrable (p i) μ)
    (hb : ∀ᶠ i in (U : Filter ι), (∫ x, |p i x| ∂μ) ≤ B)
    (hs : SmallSets μ U (fun i x => |p i x|)) :
    ∃ q : Ω → ℝ, Measurable q ∧ Integrable q μ ∧ Weak μ U p q := by
  have part (u : ι → Ω → ℝ) (hu : ∀ i, Measurable (u i))
      (hn : ∀ i x, 0 ≤ u i x) (hu' : ∀ i x, u i x ≤ |p i x|) :
      ∃ q : Ω → ℝ, Measurable q ∧ (∀ x, 0 ≤ q x) ∧ Integrable q μ ∧ Weak μ U u q := by
    have h (i) : Integrable (u i) μ :=
      (hi i).abs.mono' (hu i).aestronglyMeasurable (ae_of_all _ fun x =>
        (Real.norm_of_nonneg (hn i x)).le.trans (hu' i x))
    exact weak_nonnegative hn hu h (hb.mono fun i h' =>
      (integral_mono (h i) (hi i).abs (hu' i)).trans h')
      (hs.mono (fun i => (hi i).abs) h hu')
  obtain ⟨q, hq, _, hq', h⟩ := part (fun i x => max (p i x) 0)
    (fun i => (hm i).max measurable_const) (fun _ _ => le_max_right _ _)
    (fun _ _ => max_le (le_abs_self _) (abs_nonneg _))
  obtain ⟨r, hr, _, hr', h'⟩ := part (fun i x => max (-p i x) 0)
    (fun i => (hm i).neg.max measurable_const) (fun _ _ => le_max_right _ _)
    (fun _ _ => max_le (neg_le_abs _) (abs_nonneg _))
  have he : (fun i x => max (p i x) 0 - max (-p i x) 0) = p := by
    funext i x
    rcases le_total (p i x) 0 with hn | hn
    · rw [max_eq_right hn, max_eq_left (neg_nonneg.mpr hn), zero_sub, neg_neg]
    rw [max_eq_left hn, max_eq_right (neg_nonpos.mpr hn), sub_zero]
  have hw := h.sub h' (fun i => (hi i).pos_part)
    (fun i => (hi i).neg_part) hq' hr'
  rw [he] at hw
  exact ⟨_, hq.sub hr, hq'.sub hr', hw⟩

end JabinWang.Existence
