import JabinWang.MaterialIntegrability

/-!
# Integrable logarithmic derivatives on the closed time interval

A positive lower bound controls the inverse density. In the second
derivative of the logarithmic test, the terms with two first derivatives
are products of square integrable score components.
-/

namespace JabinWang
open MeasureTheory Set Finset InteractionFields
open scoped ENNReal RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {u : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {v : ℝ → Cell d → ℝ} {P : ℝ → InteractionFields (Cell d) d}
  {R : ReferenceEquation (Cell d) E} {K G c t : ℝ}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem ReferenceSlab.integrable_ratio (h : ReferenceSlab v P R t)
    (hc : 0 < c) (hv : ∀ s ∈ Icc 0 t, ∀ x, c ≤ v s x) (i : Fin N)
    {a : ℝ × (Fin N → Cell d) → ℝ}
    (ha : Integrable a (particleLaw (Measure.pi fun _ => torusVolume d) ρ t)) :
    Integrable (fun z => a z / v z.1 (z.2 i))
      (particleLaw (Measure.pi fun _ => torusVolume d) ρ t) := by
  let μ := particleLaw (Measure.pi fun _ => torusVolume d) ρ t
  have hx : Measurable (timePosition (X := Cell d) i) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  have hm : Measurable (fun z : ℝ × (Fin N → Cell d) => (v z.1 (z.2 i))⁻¹) :=
    (h.measurable.comp hx).inv
  have hb : MemLp (fun z => (v z.1 (z.2 i))⁻¹) ∞ μ := by
    refine memLp_top_of_bound hm.aestronglyMeasurable c⁻¹ ?_
    filter_upwards [particleLaw_time (Measure.pi fun _ => torusVolume d) ρ t] with z hz
    rw [Real.norm_eq_abs, abs_inv, abs_of_pos (hc.trans_le (hv _ hz _))]
    simpa only [one_div] using one_div_le_one_div_of_le hc (hv z.1 hz (z.2 i))
  simpa only [div_eq_mul_inv, Pi.mul_def] using ha.mul_of_top_left hb

theorem ReferenceSlab.score_mem (h : ReferenceSlab v P R t) (he : Orthonormal ℝ e)
    (hc : 0 < c) (hv : ∀ s ∈ Icc 0 t, ∀ x, c ≤ v s x)
    (hP : ∀ s ∈ Icc 0 t, (P s).FirstOrderBounds K G)
    [IsFiniteMeasure (particleLaw (Measure.pi fun _ => torusVolume d) ρ t)] (i : Fin N) :
    MemLp (referenceScore e v P i) 2 (particleLaw (Measure.pi fun _ => torusVolume d) ρ t) := by
  have hx : Measurable (timePosition (X := Cell d) i) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  let b (j : Fin d) (z : ℝ × (Fin N → Cell d)) := ((P z.1).grad j (z.2 i) / v z.1 (z.2 i)) • e j
  have hb (j : Fin d) (_ : j ∈ Finset.univ) : StronglyMeasurable (b j) :=
    (((h.grad j).comp hx).div (h.measurable.comp hx)).stronglyMeasurable.smul stronglyMeasurable_const
  have hs : StronglyMeasurable (∑ j, b j) := Finset.stronglyMeasurable_sum univ hb
  rw [show (∑ j, b j) = referenceScore e v P i by funext z; rw [sum_apply]; rfl] at hs
  refine MemLp.of_bound hs.aestronglyMeasurable (d * (G / c)) ?_
  filter_upwards [particleLaw_time (Measure.pi fun _ => torusVolume d) ρ t] with z hz
  exact referenceScore_bound he (hP z.1 hz) hc (hv z.1 hz) i z.2

theorem ReferenceSlab.weighted_log (h : ReferenceSlab v P R t) (he : Orthonormal ℝ e)
    (hc : 0 < c) (hv : ∀ s ∈ Icc 0 t, ∀ x, c ≤ v s x)
    (hu : ∀ i, MemLp (u i) 2 (particleLaw (Measure.pi fun _ => torusVolume d) ρ t))
    (hw : ∀ i, MemLp (referenceScore e v P i) 2 (particleLaw (Measure.pi fun _ => torusVolume d) ρ t))
    (i : Fin N) (k : Fin (d * d))
    (hi : Integrable (fun z => hessianSum (P z.1) (z.2 i))
      (particleLaw (Measure.pi fun _ => torusVolume d) ρ t)) :
    Integrable (weightedLogDerivative v P e u i k)
      (particleLaw (Measure.pi fun _ => torusVolume d) ρ t) := by
  have hx : Measurable (timePosition (X := Cell d) i) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  have hess : Integrable (fun z => (P z.1).hess k (z.2 i))
      (particleLaw (Measure.pi fun _ => torusVolume d) ρ t) :=
    hi.mono' ((h.hess k).comp hx).aestronglyMeasurable
      (ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le (hessianSum_entry _ _ _))
  let j := finProdFinEquiv.symm k
  have hx₁ := (hw i).inner_const (𝕜 := ℝ) (e j.1)
  have hx₂ := (hw i).inner_const (𝕜 := ℝ) (e j.2)
  have hs := (hu i).inner_const (𝕜 := ℝ) (e j.2)
  have hi' := (hs.integrable_mul hx₁).add
    ((h.integrable_ratio hc hv i hess).sub (hx₂.integrable_mul hx₁))
  unfold weightedLogDerivative
  simpa only [Pi.add_def, Pi.mul_def, Pi.sub_def, referenceScore_component he,
    j] using hi'

end JabinWang
