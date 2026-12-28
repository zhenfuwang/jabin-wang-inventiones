import JabinWang.WeightedRows
import JabinWang.PeriodicProductRule
import JabinWang.ReferenceWeight

/-!
# Testing the observed weak derivative with a logarithmic gradient
-/

namespace JabinWang

open MeasureTheory Filter FirstOrder
open Finset
open scoped RealInnerProductSpace ENNReal Topology

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {u w : Fin N → ℝ × (Fin N → Cell d) → E}
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {i l : Fin N}
  {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ}
  {U L : Fin d → Cell d → ℝ} {K B G c M β s T : ℝ}
  {b ψ r : Cell d → ℝ} {g : Fin d → Cell d → ℝ}
  {D : InteractionFields (Cell d) d} {f : Cell d → ℝ} {A : ℝ}
  {μ : Measure (ℝ × (Fin N → Cell d))} [IsProbabilityMeasure μ]

namespace FirstOrder.Slice

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {X : Ω → Cell d} {v : Fin d → Ω → ℝ} {a : Fin d} {j : Fin d}

private theorem smooth_parts (ho : ScoreObservation ν X v)
    (hψ : PeriodicTest ψ) (hb : PeriodicTest b) (j : Fin d) :
    (∫ z, cellPartial j ψ (X z) * b (X z) ∂ν) =
      -((∫ z, (v j z * ψ (X z)) * b (X z) ∂ν) +
        (∫ z, ψ (X z) * cellPartial j b (X z) ∂ν)) := by
  have he := ho.score j _ (hψ.product hb)
  have h₁ := (hψ.partial j).memLp_comp ν ho.measurable
  have h₂ := hψ.memLp_comp ν ho.measurable
  have hi : Integrable (fun z => cellPartial j ψ (X z) * b (X z)) ν :=
    (h₁.integrable le_top).mul_of_top_left (hb.memLp_comp ν ho.measurable)
  have hk : Integrable (fun z => ψ (X z) * cellPartial j b (X z)) ν :=
    (h₂.integrable le_top).mul_of_top_left ((hb.partial j).memLp_comp ν ho.measurable)
  rw [hψ.product_partial hb,integral_add hi hk] at he
  simp only [mul_assoc]
  linarith only [he]

/-- Pass to the log gradient in a one-coordinate weak identity.
The shifted square bound controls the derivative of the smoothed
gradient under the observed law. -/
theorem score_coordinate (h : Slice D r c G) (ho : ScoreObservation ν X v)
    (k : Fin (d*d)) (hψ : PeriodicTest ψ) :
    (∫ z, score D r (row k) (X z) * cellPartial (col k) ψ (X z) ∂ν) =
      -(∫ z, weight D r X v k z * ψ (X z) ∂ν) := by
  obtain ⟨_,hs⟩ := h.slope_square ho k
  have hb := h.score_bound (row k)
  have hm := h.score_meas (row k)
  have hp := h.score_periodic (row k)
  have hv := hψ.memLp_comp ν ho.measurable
  have ht := hs.smooth_limit ho.measurable ho.ac (h.slope_meas k) (h.slope_local k)
  have hd : Tendsto (fun n => ∫ z, ψ (X z) * smoothSeq volume (slope D r k) n (X z) ∂ν)
      atTop (𝓝 (∫ z, ψ (X z) * slope D r k (X z) ∂ν)) :=
    (ht.smul_of_bounded hv).integral
  have h₁ := ho.weight_limit hm hb (((hψ.partial (col k)).memLp_comp ν ho.measurable).integrable le_top)
  have h₂ := ho.weight_limit hm hb ((ho.integrable (col k)).mul_of_top_left hv)
  have he := tendsto_nhds_unique h₁ ((h₂.add hd).neg.congr'
    (Eventually.of_forall fun n => by
      have hu := smooth_parts ho hψ (smoothSeq_potential hm hp hb n) (col k)
      simp only [cellPartial,(h.derivative k).smoothSeq (bounded_cell_local hm hb)] at hu
      exact hu.symm))
  have hi := ((ho.integrable (col k)).mul_of_top_left hv).mul_of_top_left
    (bounded_cell_comp ν ho.measurable hm hb)
  have hi' := (memLp_one_iff_integrable.mp ht.limit).mul_of_top_right hv
  simp only [Pi.mul_apply] at he
  simp_rw [mul_comm (score D r (row k) _)]
  rw [he]
  refine congrArg Neg.neg ?_
  refine (integral_add hi hi').symm.trans (integral_congr_ae (ae_of_all _ fun z => ?_))
  simp only [Pi.mul_apply,weight,slope]
  ring

end FirstOrder.Slice
end JabinWang
