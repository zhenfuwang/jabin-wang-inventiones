import JabinWang.ExistenceFormLimit
import JabinWang.FieldApproximation

/-!
# Changing the field in a particle test
-/

namespace JabinWang
noncomputable section

namespace Existence

open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace ContDiff

variable {N d : ℕ} {T K C ε : ℝ} {U : Ultrafilter ℕ} {v : Population N d T}
  {q : ℕ → Population N d T} {b g : SpaceTime N d → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d} {σ : ℝ}
  {P : Initial N d} {φ : SpaceTime N d → ℝ} {w : Fin N → SpaceTime N d → E}

variable {e : Fin d → E} {G : ℕ → Cell d → E} {H : Cell d → E}

def componentChange (F H : Cell d → E) (e : Fin d → E) (j : Fin d) (x : Cell d) :=
  fieldComponent F e j x - fieldComponent H e j x

def driftChange (F H : Cell d → E) (e : Fin d → E)
    (φ : SpaceTime N d → ℝ) (z : SpaceTime N d) :=
  ∑ i, ∑ j, componentChange F H e j (z.2 i) * dx i j φ z

theorem regular_change (F H : Cell d → E) (e : Fin d → E) (σ : ℝ)
    (φ : SpaceTime N d → ℝ) (z : SpaceTime N d) :
    regularParticleTest e F σ φ z =
      regularParticleTest e H σ φ z + driftChange F H e φ z := by
  rw [regularParticleTest,regularParticleTest,driftChange]
  conv_rhs => rw [add_assoc,← Finset.sum_add_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  simp only [movingTest,configurationTest,dx,jointPartial,inner_sum,real_inner_smul_right]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold componentChange fieldComponent
  ring

theorem componentChange_top (h : FieldApproximation F f e G) (n : ℕ) (j : Fin d) :
    MemLp (componentChange (G n) (G 0) e j) ⊤ (torusVolume d) :=
  (h.bounded n j).sub (h.bounded 0 j)

theorem driftChange_integral
    (hi : ∀ (i : Fin N) (j : Fin d),
      Integrable (fun z => componentChange F H e j (z.2 i) * dx i j φ z) (law v T)) :
    Integrable (driftChange F H e φ) (law v T) ∧
    (∫ z, driftChange F H e φ z ∂law v T) =
      ∑ i, ∑ j, ∫ z, componentChange F H e j (z.2 i) * dx i j φ z ∂law v T := by
  have hj (i) (_ : i ∈ Finset.univ) := integrable_finset_sum Finset.univ (fun j _ => hi i j)
  refine ⟨integrable_finset_sum _ hj,?_⟩
  unfold driftChange
  rw [integral_finset_sum _ hj]
  exact Finset.sum_congr rfl fun i _ => integral_finset_sum _ (fun j _ => hi i j)

theorem driftChange_approx (h : FieldApproximation F f e G) (hφ : MovingConfiguration φ)
    (v : Population N d T) (n : ℕ) :
    Integrable (driftChange (G n) (G 0) e φ) (law v T) ∧
    (∫ z, driftChange (G n) (G 0) e φ z ∂law v T) =
      ∑ i, ∑ j, ∫ z, componentChange (G n) (G 0) e j (z.2 i) * dx i j φ z ∂law v T :=
  driftChange_integral fun i j => integrable_law_top v le_rfl
    ((moving_top T (dx_moving hφ i j)).mul' (lift_top (componentChange_top h n j) i))

end Existence

end

end JabinWang
