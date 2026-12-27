import JabinWang.DelortParts
import JabinWang.ReferenceWeight

/-!
# Cancellation under the reference law

Only the density and its weak gradient are assumed bounded. The
score can be unbounded. Multiplying the observable by the reference
density before applying Fubini removes this potential singularity.
-/

namespace JabinWang.Inviscid
open MeasureTheory Finset FirstOrder
open scoped ENNReal

variable {d : ℕ} {K : Fin d → Cell d → ℝ} {D r : Cell d → ℝ} {s : Fin d → Cell d → ℝ}

structure ScoreSlice (r : Cell d → ℝ) (s : Fin d → Cell d → ℝ) : Prop where
  measurable : Measurable r
  nonneg : ∀ x, 0 ≤ r x
  mass : (∫ x, r x ∂torusVolume d) = 1
  score_meas : ∀ j, Measurable (s j)
  weak : TorusW11 r (fun j x => r x * s j x)
  bounded : ∃ R : ℝ, ∀ x, |r x| ≤ R
  gradient : ∃ H : ℝ, ∀ j x, |r x * s j x| ≤ H

namespace ScoreSlice

theorem probability (h : ScoreSlice r s) : IsProbabilityMeasure (law r) :=
  isProbabilityMeasure_withDensity_of_mass h.nonneg h.mass

theorem change (h : ScoreSlice r s) (g : Cell d → ℝ) :
    (∫ x, g x ∂law r) = ∫ x, r x * g x ∂torusVolume d := by
  rw [law, integral_withDensity_eq_integral_toReal_smul h.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h.nonneg _), smul_eq_mul]

theorem integrable_iff (h : ScoreSlice r s) (g : Cell d → ℝ) :
    Integrable g (law r) ↔ Integrable (fun x => r x * g x) (torusVolume d) := by
  rw [law, integrable_withDensity_iff_integrable_smul' h.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h.nonneg _), smul_eq_mul]

theorem integrable (h : ScoreSlice r s) {g : Cell d → ℝ} (hg : Integrable g (torusVolume d)) :
    Integrable g (law r) :=
  (h.integrable_iff g).mpr (hg.bdd_mul h.measurable.aestronglyMeasurable h.bounded)

private theorem expand (r : Cell d → ℝ) (K : Fin d → Cell d → ℝ)
    (D : Cell d → ℝ) (s : Fin d → Cell d → ℝ) (x z : Cell d) :
    r x * pairField K D s x z =
      (∑ j, K j (x - z) * (r x * s j x)) + D (x - z) * r x := by
  simp only [pairField, mul_add, mul_sum, mul_left_comm (r x), mul_comm (r x) (D _)]

private theorem weighted {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → Cell d} (h : ScoreSlice r s) (hX : Measurable X)
    (hk : ∀ j, Integrable (fun p => K j (X p - Y p)) μ)
    (hd : Integrable (fun p => D (X p - Y p)) μ) :
    (∀ j, Integrable (fun p => K j (X p - Y p) * (r (X p) * s j (X p))) μ) ∧
      Integrable (fun p => D (X p - Y p) * r (X p)) μ := by
  obtain ⟨R, hR⟩ := h.bounded
  obtain ⟨H, hH⟩ := h.gradient
  refine ⟨fun j => (hk j).mul_of_top_left (memLp_top_of_bound
    (((h.measurable.mul (h.score_meas j)).comp hX).aestronglyMeasurable) H
      (ae_of_all _ fun p => hH j (X p))), hd.mul_of_top_left ?_⟩
  exact memLp_top_of_bound (h.measurable.comp hX).aestronglyMeasurable R
    (ae_of_all _ fun p => hR (X p))

theorem cancellation (h : ScoreSlice r s) (hk : IntegrableKernel K D) :
    ColumnCancellation (law r) (pairField K D s) := by
  have hv (z : Cell d) := h.weighted (X := id) (Y := fun _ => z) measurable_id
    (fun j => (hk.density j).right z) (hk.divergence.right z)
  dsimp only [id_eq] at hv
  refine ⟨pairField_measurable hk.measurable hk.divergence.measurable h.score_meas,
    ?_, fun x => ?_, fun z => ?_, fun z => ?_⟩
  · have hw := h.weighted (X := Prod.fst) (Y := Prod.snd) measurable_fst
      (fun j => (hk.density j).pair) hk.divergence.pair
    have hi := (integrable_finset_sum univ fun j _ => hw.1 j).add hw.2
    have hm := h.measurable.ennreal_ofReal
    rw [law, prod_withDensity hm hm, integrable_withDensity_iff_integrable_smul'
      (show Measurable (fun p : Cell d × Cell d => ENNReal.ofReal (r p.1) *
        ENNReal.ofReal (r p.2)) from (hm.comp measurable_fst).mul (hm.comp measurable_snd))
      (ae_of_all _ fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
    refine (hi.bdd_mul (h.measurable.comp measurable_snd).aestronglyMeasurable
      ⟨_, fun p => h.bounded.choose_spec p.2⟩).congr (ae_of_all _ fun p => ?_)
    simp only [Pi.add_apply, ENNReal.toReal_mul, ENNReal.toReal_ofReal (h.nonneg _),
      smul_eq_mul, Function.uncurry, Function.comp_apply]
    rw [mul_comm (r p.1) (r p.2), mul_assoc, expand]
  · exact h.integrable ((integrable_finset_sum univ fun j _ =>
      ((hk.density j).left x).mul_const (s j x)).add (hk.divergence.left x))
  · rw [h.integrable_iff]
    simp_rw [expand]
    exact (integrable_finset_sum univ fun j _ => (hv z).1 j).add (hv z).2
  · rw [h.change]
    simp_rw [expand]
    rw [integral_add (integrable_finset_sum univ fun j _ => (hv z).1 j) (hv z).2,
      integral_finset_sum univ (fun j _ => (hv z).1 j),
      hk.weak_parts h.weak h.bounded.choose_spec h.gradient.choose_spec, add_neg_cancel]

end ScoreSlice
end JabinWang.Inviscid
