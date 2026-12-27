import JabinWang.PowerCurrent
import JabinWang.PowerReflection

/-!
# Material time derivatives under the full particle law

The reference equation here already includes the drift in the time
derivative. Its remaining transport term is bounded. This avoids any
integral of the external speed at the terminal time.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {F : Cell d → E} {t σ M B : ℝ} {v : ℝ → Cell d → ℝ}
  {P : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}

theorem ParticleTestingData.integrable_hessian (h : ParticleTestingData ρ w e F t)
    (ht : 0 ≤ t) (he : Orthonormal ℝ e) (hf : FisherData ρ w t)
    (hs : ReferenceSlab v P R t) (hp : HessianPower P t M) (i : Fin N) :
    Integrable (fun z => hessianSum (P z.1) (z.2 i))
      (particleLaw (Measure.pi fun _ => torusVolume d) ρ t) := by
  haveI := particleLaw_finite h.measurable h.nonneg h.mass
  let g := fun z : ℝ × Cell d => hessianSum (P z.1) z.2
  let G := fun z => if z.1 ∈ Icc (0 : ℝ) t then g z ^ 2 else 0
  have hm : Measurable g := Finset.measurable_sum _ fun k _ =>
    continuous_abs.measurable.comp (hs.hess k)
  have hm' : Measurable G := Measurable.ite (measurableSet_Icc.preimage measurable_fst)
    (hm.pow_const 2) measurable_const
  have hG : ∀ᵐ s ∂volume, CellLp (fun x => |G (s, x)|) (max 0 M) := by
    filter_upwards [ae_imp_of_ae_restrict hp] with s hq
    by_cases hx : s ∈ Icc 0 t
    · simp only [G, hx, if_true, abs_of_nonneg (sq_nonneg (_ : ℝ))]
      exact { hq hx with bound := (hq hx).bound.trans (le_max_right _ _) }
    · simp only [G, hx, if_false, abs_zero]
      exact ⟨measurable_const, fun _ _ => rfl, MemLp.zero', by simp⟩
  have hi := h.integrable_power ht he hf hm' hG i
  have hx : Measurable (timePosition (X := Cell d) i) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  refine ((integrable_const (1 : ℝ)).add hi).mono' (hm.comp hx).aestronglyMeasurable ?_
  filter_upwards [particleLaw_time (Measure.pi fun _ => torusVolume d) ρ t] with z hz
  simp only [Pi.add_apply, timePosition, G, hz, if_true, g, Real.norm_eq_abs,
    abs_of_nonneg (hessianSum_nonneg _ _)]
  nlinarith [sq_nonneg (hessianSum (P z.1) (z.2 i) - 1)]

theorem SlabEquation.integrable_time (h : SlabEquation v P R e σ t)
    (ht : 0 ≤ t) (hm : Measurable (Function.uncurry R.dt))
    [IsFiniteMeasure (particleLaw (Measure.pi fun _ => torusVolume d) ρ t)] (i : Fin N)
    (hi : Integrable (fun z => hessianSum (P z.1) (z.2 i))
      (particleLaw (Measure.pi fun _ => torusVolume d) ρ t)) :
    Integrable (fun z => R.dt z.1 (z.2 i))
      (particleLaw (Measure.pi fun _ => torusVolume d) ρ t) := by
  obtain ⟨B, hb⟩ := h.bounded
  have hx : Measurable (timePosition (X := Cell d) i) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  refine ((hi.const_mul |σ|).add (integrable_const B)).mono' (hm.comp hx).aestronglyMeasurable ?_
  have hpos := particleLaw_ae_timePosition ρ (right_mem_Icc.mpr ht)
    ((h.trace.and h.equation).and hb)
  filter_upwards [hpos] with z hz
  obtain ⟨⟨htr, heq⟩, hbound⟩ := hz i
  simp only [timePosition] at htr heq hbound
  rw [Real.norm_eq_abs, eq_sub_of_add_eq heq]
  refine (abs_sub _ _).trans (add_le_add ?_ hbound)
  rw [abs_mul, htr]
  exact mul_le_mul_of_nonneg_left
    (abs_trace_le_hessian_sum (d := d) (fun k => (P z.1).hess k (z.2 i))) (abs_nonneg _)

end JabinWang
