import JabinWang.DiagonalDensity
import JabinWang.DiagonalPotential
import JabinWang.ReferenceColumn
import JabinWang.DelortSlice

/-!
# The divergence-free remainder of a bounded interaction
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

/-- Both fields have the same divergence on smooth periodic tests. -/
theorem DiagonalDensity.remainder (hl : DiagonalDensity κ L B)
    (hu : DiagonalPotential (kernelDiv κ) (fun _ => U) K) :
    IntegrableKernel (fun j x => L j x - U j x) 0 := by
  have hi (j) : Integrable (U j) (torusVolume d) :=
    Integrable.of_bound (hu.measurable () j).aestronglyMeasurable K (ae_of_all _ (hu.entry () j))
  refine ⟨fun j => (hl.density j).measurable.sub (hu.measurable () j),
    fun j b x => congrArg₂ (· - ·) ((hl.density j).periodic b x) (hu.periodic () j b x),
    fun j => (hl.density j).integrable.sub (hi j),measurable_const,
    fun _ _ => rfl,integrable_const 0,?_⟩
  intro φ hφ
  have he := hu.action () φ hφ
  change -(∑ j, κ j (cellPartial j φ)) = -(∑ j, ∫ x, U j x * cellPartial j φ x ∂torusVolume d)
    at he
  simp_rw [fun j => (hl.density j).action _ (hφ.partial j)] at he
  have hm (j) : MemLp (cellPartial j φ) ∞ (torusVolume d) := by
    obtain ⟨C,hC⟩ := (hφ.partial j).bounded
    exact memLp_top_of_bound (hφ.partial j).1.continuous.aestronglyMeasurable C (ae_of_all _ hC)
  simp only [kernelDiv,functionKernel,sub_mul,Pi.zero_apply,zero_mul,integral_zero]
  have hsub (j) :
      (∫ x, L j x * cellPartial j φ x - U j x * cellPartial j φ x ∂torusVolume d) =
        (∫ x, L j x * cellPartial j φ x ∂torusVolume d) -
        ∫ x, U j x * cellPartial j φ x ∂torusVolume d :=
    integral_sub ((hl.density j).integrable.mul_of_top_left (hm j))
      ((hi j).mul_of_top_left (hm j))
  simp_rw [hsub]
  rw [sum_sub_distrib,neg_inj.mp he,sub_self,neg_zero]

theorem RelativeFlow.State.scoreSlice (hr : RelativeFlow.State r g c G) :
    Inviscid.ScoreSlice r (RelativeFlow.score r g) := by
  have he : (fun j x => r x * RelativeFlow.score r g j x) = g := by
    funext j x
    exact mul_div_cancel₀ _ (hr.pos x).ne'
  refine ⟨hr.continuous.measurable,fun x => (hr.pos x).le,hr.mass,
    fun j => (hr.score_obs j).measurable,?_,⟨G,hr.upper⟩,G,?_⟩
  · rw [he]
    exact hr.toTorusW11
  · intro j x
    rw [show r x * RelativeFlow.score r g j x = g j x from congrFun (congrFun he j) x]
    exact hr.bound j x

/-- The part of the bounded kernel that remains after matching the
divergence pairs with the logarithmic gradient. -/
noncomputable def remainderPair (L U : Fin d → Cell d → ℝ)
    (r : Cell d → ℝ) (g : Fin d → Cell d → ℝ) :=
  Inviscid.pairField (fun j x => L j x - U j x) 0 (RelativeFlow.score r g)

theorem DiagonalDensity.cancellation (hl : DiagonalDensity κ L B)
    (hu : DiagonalPotential (kernelDiv κ) (fun _ => U) K) (hr : RelativeFlow.State r g c G) :
    ColumnCancellation (law r) (remainderPair L U r g) :=
  hr.scoreSlice.cancellation (hl.remainder hu)
end JabinWang
