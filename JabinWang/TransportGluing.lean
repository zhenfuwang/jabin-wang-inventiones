import JabinWang.TransportOptimum
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Composition.Lemmas

/-!
# Gluing two transport plans

Orient both plans out of the middle marginal. Conditional on this
common point, sample the two endpoints independently. Forgetting the
middle coordinate gives the desired coupling of the outer laws.
-/

namespace JabinWang
open MeasureTheory ProbabilityTheory Set

variable {X : Type*} [MeasurableSpace X] {μ ν ξ : Measure X} {π γ : Measure (X × X)}

def leftPair (z : X × X × X) : X × X := (z.1, z.2.1)
def rightPair (z : X × X × X) : X × X := (z.1, z.2.2)

theorem measurable_leftPair : Measurable (leftPair (X := X)) :=
  measurable_fst.prodMk (measurable_fst.comp measurable_snd)

theorem measurable_rightPair : Measurable (rightPair (X := X)) :=
  measurable_fst.prodMk (measurable_snd.comp measurable_snd)

theorem IsTransportPlan.outer (hπ : IsTransportPlan ν μ π) (hγ : IsTransportPlan ν ξ γ)
    {ω : Measure (X × X × X)} (hl : ω.map leftPair = π) (hr : ω.map rightPair = γ) :
    IsTransportPlan μ ξ (ω.map Prod.snd) := by
  constructor
  · rw [← hπ.second, ← hl, Measure.map_map measurable_snd measurable_leftPair,
      Measure.map_map measurable_fst measurable_snd]
    rfl
  · rw [← hγ.second, ← hr, Measure.map_map measurable_snd measurable_rightPair,
      Measure.map_map measurable_snd measurable_snd]
    rfl

theorem IsTransportPlan.glue [StandardBorelSpace X] [IsProbabilityMeasure ν]
    (hπ : IsTransportPlan ν μ π) (hγ : IsTransportPlan ν ξ γ) :
    ∃ ω : Measure (X × X × X),
      ω.map leftPair = π ∧ ω.map rightPair = γ ∧ IsTransportPlan μ ξ (ω.map Prod.snd) := by
  haveI : Nonempty X := ⟨(nonempty_of_measure_ne_zero (show ν univ ≠ 0 by simp)).choose⟩
  haveI := hπ.probability
  haveI := hγ.probability
  let K := π.condKernel ×ₖ γ.condKernel
  let ω := ν ⊗ₘ K
  have hl : ω.map leftPair = π := by
    change (ν ⊗ₘ K).map (Prod.map id Prod.fst) = π
    rw [← Measure.compProd_map measurable_fst]
    rw [← Kernel.fst_eq]
    rw [show K.fst = π.condKernel from Kernel.fst_prod _ _, ← hπ.first]
    exact Measure.disintegrate π π.condKernel
  have hr : ω.map rightPair = γ := by
    change (ν ⊗ₘ K).map (Prod.map id Prod.snd) = γ
    rw [← Measure.compProd_map measurable_snd]
    rw [← Kernel.snd_eq]
    rw [show K.snd = γ.condKernel from Kernel.snd_prod _ _, ← hγ.first]
    exact Measure.disintegrate γ γ.condKernel
  exact ⟨ω, hl, hr, hπ.outer hγ hl hr⟩

end JabinWang
