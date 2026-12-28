import JabinWang.MomentSolution
import Checks.ShearWeak

/-!
# Uniform tails at the transverse inverse square singularity
-/

namespace JabinWang

namespace Checks.ShearBoundary

open MeasureTheory Filter Set Shear Waves
open scoped ENNReal Topology

noncomputable section


open Existence (System Initial Population law PopulationLimit region truncate)

variable {N : ℕ} {T : ℝ}

def inverseSquare (x : Cell 4) := power (m := 3) 2 (transverse x)

theorem inverseSquare_form : FormMultiplier inverseSquare := by
  obtain ⟨C,hC⟩ := strict_endpoint.2.2.2
  exact ⟨C,form_lift hC⟩

/-- The same threshold works at all particle positions and for every
member of the selected sequence, even if the external drifts do not
converge. The singular observable need not be the driving field. -/
theorem inverseSquare_uniform (L : System 4 E) (G : ℕ → System 4 E)
    (P : Initial N 4) (hT : 0 ≤ T)
    (he : ∀ n, (G n).production N T = L.production N T) (U : Ultrafilter ℕ) :
    ∃ (q : ℕ → Population N 4 T) (v : Population N 4 T),
      (∀ n, (G n).Evolution P T (q n)) ∧ PopulationLimit U q v ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ n (i : Fin N),
        (∫ z, ‖inverseSquare (z.2 i) - truncate inverseSquare m (z.2 i)‖ ∂law (q n) T) ≤ ε := by
  obtain ⟨K,hK⟩ := (L.production N T).envelope
  obtain ⟨q,v,hq,hc,_,_,hl⟩ := L.moment_cluster P U hT G he hK
  have hm : Measurable inverseSquare :=
    (power_measurable 3 2).comp (transverse_preserving 3).measurable
  refine ⟨q,v,hq,hl,fun ε hε => ?_⟩
  filter_upwards [Existence.MomentControl.tails P
    (Existence.shiftFactor_pos K T L.positive) hT inverseSquare_form hm hε] with m hb
  exact fun n => hb (q n) (hc n)

end

end Checks.ShearBoundary

end JabinWang
