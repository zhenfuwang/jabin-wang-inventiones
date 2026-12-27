import JabinWang.Resample

/-!
# Squared norms of coordinate projections
-/

namespace JabinWang
namespace CoordinateProjection

open MeasureTheory Finset
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {N k : ℕ} {μ : Measure X} [IsProbabilityMeasure μ]
  {f g : (Fin N → X) → ℝ}

noncomputable def energy (μ : Measure X) (f : (Fin N → X) → ℝ) (S : Finset (Fin N)) :=
  ∫ x, keep μ S f x ^ 2 ∂law μ N

theorem energy_nonneg (μ : Measure X) (f : (Fin N → X) → ℝ) (S : Finset (Fin N)) :
    0 ≤ energy μ f S := integral_nonneg fun _ => sq_nonneg _

/-- Center f with respect to coordinate i, keeping all other labels fixed. -/
noncomputable def diff (μ : Measure X) (i : Fin N) (f : (Fin N → X) → ℝ) :=
  f - keep μ (univ.erase i) f

theorem measurable_diff (μ : Measure X) [IsProbabilityMeasure μ] (i : Fin N)
    (hf : Measurable f) : Measurable (diff μ i f) :=
  hf.sub (measurable_keep μ _ hf)

theorem diff_sq (i : Fin N) (hf : Measurable f) (hi : MemLp f 2 (law μ N)) :
    MemLp (diff μ i f) 2 (law μ N) :=
  hi.sub (keep_sq _ hf hi)

theorem keep_diff (i : Fin N) (S : Finset (Fin N))
    (hf : Measurable f) (hi : MemLp f 2 (law μ N)) :
    keep μ S (diff μ i f) =ᵐ[law μ N] keep μ S f - keep μ (S.erase i) f := by
  have ht := hi.integrable (by norm_num)
  have he : S ∩ univ.erase i = S.erase i := by ext; simp [and_comm]
  have hk := nested S (univ.erase i) hf ht
  rw [he] at hk
  exact (keep_sub S ht ((keep_sq _ hf hi).integrable (by norm_num))).trans
    ((ae_eq_refl _).sub hk)

/-- Pythagoras for two successive observations. The gain in energy is
itself a projection energy, so the identity can be iterated. -/
theorem energy_diff (i : Fin N) (S : Finset (Fin N))
    (hf : Measurable f) (hi : MemLp f 2 (law μ N)) :
    energy μ (diff μ i f) S = energy μ f S - energy μ f (S.erase i) := by
  have ha := keep_sq S hf hi
  have hb := keep_sq (S.erase i) hf hi
  have hc := pairing (erase_subset i S) hf hi hf hi
  have hd := pairing (Subset.refl (S.erase i)) hf hi hf hi
  rw [← hd] at hc
  have hm : Integrable (fun x => keep μ S f x * keep μ (S.erase i) f x) (law μ N) :=
    ha.integrable_mul hb
  unfold energy
  refine Eq.trans (integral_congr_ae ((keep_diff i S hf hi).pow_const 2)) ?_
  simp only [Pi.pow_apply, Pi.sub_apply, sub_sq, mul_assoc]
  have hl : Integrable (fun x => keep μ S f x ^ 2 -
      2 * (keep μ S f x * keep μ (S.erase i) f x)) (law μ N) :=
    ha.integrable_sq.sub (hm.const_mul 2)
  rw [integral_add hl hb.integrable_sq,
    integral_sub ha.integrable_sq (hm.const_mul _), integral_const_mul, hc]
  simp only [sq]
  ring

theorem energy_erase (i : Fin N) (S : Finset (Fin N))
    (hf : Measurable f) (hi : MemLp f 2 (law μ N)) :
    energy μ f (S.erase i) ≤ energy μ f S := by
  exact sub_nonneg.mp ((energy_nonneg _ _ _).trans_eq (energy_diff i S hf hi))

end CoordinateProjection

end JabinWang
