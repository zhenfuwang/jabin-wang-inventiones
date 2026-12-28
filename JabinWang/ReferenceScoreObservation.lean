import JabinWang.SignedTransfer
import JabinWang.TransposedCentering

/-!
# Weak integration by parts for the score of a first-order reference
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
  {D : InteractionFields (Cell d) d} {f : Cell d → ℝ} {A C J : ℝ}
  {μ : Measure (ℝ × (Fin N → Cell d))} [IsProbabilityMeasure μ]

variable {k : Fin (d*d)}

namespace RelativeFlow.State

theorem score_observation (h : State r g c G) :
    ScoreObservation (law r) id (RelativeFlow.score r g) := by
  haveI := h.probability
  refine ⟨measurable_id,fun hp => (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_of_ae hp),?_,fun j => ?_⟩
  · intro j φ hφ
    simp only [id_eq,h.weighted,h.toTorusW11.weak j φ hφ,neg_neg]
    rw [law,integral_withDensity_eq_integral_toReal_smul h.continuous.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun x => by
      simp only [ENNReal.toReal_ofReal (h.pos x).le,smul_eq_mul])
  · exact (bounded_cell_comp (law r) measurable_id (h.score_obs j).measurable
      (h.score_bound j)).integrable le_top

theorem reverse_mean_zero (hr : State r g c G) (hk : KernelSplit κ W U K) :
    (∑ k : Fin (d*d), ∫ x, RelativeFlow.score r g (col k) x *
      (∫ y, reverseEntry r g W (row k) (col k) x y ∂law r) ∂law r) = 0 := by
  haveI := hr.probability
  rw [← finProdFinEquiv.sum_comp,Fintype.sum_prod_type]
  simp only [row,col,Equiv.symm_apply_apply,reverseEntry,
    fun a j x => hr.transpose_mean a (hk.matrix_per a j) x]
  exact hr.score_observation.convolution_double hk hr

end RelativeFlow.State
end JabinWang
