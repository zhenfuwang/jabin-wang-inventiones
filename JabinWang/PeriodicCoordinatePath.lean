import JabinWang.PeriodicCoordinateAnnihilation
import JabinWang.PeriodicResolvedTraces

/-!
# Uniformity and stability at each time of a projected equation
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

variable {k g : Config N d → ℝ}


variable {m : ℕ} {c : Fin m ↪ Fin d} {u v : Config N m → ℝ}
  {ε : ℝ} {i : Fin N} {j : Fin d}

variable {C D : ℝ → Axis N d → ℝ} {μ : ℝ → Config N d → ℝ}

namespace ResolvedPath

variable (h : ResolvedPath (Retained c) ρ C b σ T)
include h

/-- All coordinates omitted by the resolving tests remain uniform,
jointly and independently of the retained ones. -/
theorem uniformComplement (ht : t ∈ Icc 0 T) : UniformComplement c (ρ t) :=
  (retained_iff c (h.full.measurable t ht) ((h.budget t ht).terminal ht.1)).mp (h.recovery ht).2

theorem flat (ht : t ∈ Icc 0 T) (hj : j ∉ range c) (i : Fin N) :
    FlatDirection (ρ t) i j := (h.uniformComplement ht).flat hj i

theorem coordinate_contraction (h' : ResolvedPath (Retained c) μ D b σ T)
    (ht : t ∈ Icc 0 T) :
    (∫ x, ‖(ρ t - μ t) x‖ ∂base N d)^2 / 8 ≤ jensenShannon (ρ t) (μ t) ∧
    jensenShannon (ρ t) (μ t) ≤ jensenShannon (ρ 0) (μ 0) := by
  have hz := left_mem_Icc.mpr h.time
  exact h.contraction h' ((h.uniformComplement hz).average
    (h'.uniformComplement hz)).determines ht

end ResolvedPath

end PeriodicFlow

end JabinWang
