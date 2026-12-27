import JabinWang.ExistenceSingle
import JabinWang.ExistenceMass

/-!
# Existence of a density and its weak spatial derivatives

The equation on the closed spatial cell comes from separation with an unnormalized exponential trial. Testing the resulting equation in time recovers normalization.
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {N d : ℕ} {T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace System
variable (L : System d E)
  (P : Initial N d)

theorem balance (hT : 0 ≤ T) :
    Balance P.S (L.production N T) Gradient (L.residual P) where
  time := hT
  domain := gradient_domain N d T
  observable := L.residual_observable P
  add u w := ⟨u.add w, L.residual_add P u w⟩
  mul u c := ⟨u.scale c, L.residual_scale P u c⟩
  mass := L.residual_mass P T
  single u h := ⟨u.witness h, u.witness_gradient h, L.single P u h hT⟩

/-- All tests hold for a single solution. No time-slice or endpoint
regularity is specified on the exceptional set. -/
structure Evolution (T : ℝ) (v : Population N d T) : Prop where
  finite : v.FiniteCost
  gradient : Gradient v
  equation : ∀ u, L.residual P u v = 0
  mass : ∀ᵐ s ∂volume.restrict (Ioc 0 T), slice (base N d) v.p s = 1
  energy : ∀ᵐ s ∂volume.restrict (Ioc 0 T), slice (base N d) v.H s +
    (∫ r in Ioc 0 s, slice (base N d) ((L.production N T).value v) r) ≤ P.S

theorem exists_evolution (hT : 0 ≤ T) : ∃ v : Population N d T, L.Evolution P T v := by
  obtain ⟨v,hf,hg,hr,he⟩ := (L.balance P hT).exists_solution
  exact ⟨v,hf,hg,hr,L.mass_ae P hT hr,he⟩

end System

end JabinWang.Existence
