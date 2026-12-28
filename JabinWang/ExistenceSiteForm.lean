import JabinWang.ExistenceMultiplier

/-!
# Bounded-coefficient formulas for a single spatial observation
-/

namespace JabinWang
namespace Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace ContDiff

variable {N d : ℕ} {T s : ℝ}
  {v : Population N d T} {b : SpaceTime N d → ℝ}

variable {k : Cell d → ℝ} {φ : Config N d → ℝ}

/-- First-order form of a one-particle action. -/
noncomputable def siteForm (h : TorusMultiplier k) (i : Fin N) (φ : Config N d → ℝ)
    (x : Config N d) : ℝ :=
  φ x * (∫ y, k y ∂torusVolume d) - ∑ j, jointPartial i j φ x * h.field j (x i)

theorem siteForm_integrable (h : TorusMultiplier k) (i : Fin N) (hφ : JointPeriodicTest φ) :
    Integrable (siteForm h i φ) (base N d) :=
  ((spatial_integrable hφ).mul_const _).sub (integrable_finset_sum _ fun j _ =>
    (spatial_integrable (partial_joint hφ i j)).mul_of_top_left
      ((h.field_top j).comp_measurePreserving (measurePreserving_eval
        (fun _ : Fin N => torusVolume d) i)))

theorem siteForm_integral (h : TorusMultiplier k) (i : Fin N) (hφ : JointPeriodicTest φ) :
    (∫ x, siteForm h i φ x ∂base N d) = ∫ x, φ x * k (x i) ∂base N d := by
  have hi := (measurePreserving_eval
    (fun _ : Fin N => torusVolume d) i).integrable_comp_of_integrable h.integrable
  have hj : Integrable (fun x => φ x * k (x i)) (base N d) :=
    hi.bdd_mul hφ.1.continuous.aestronglyMeasurable hφ.2.2
  refine integral_eq_of_update (torusVolume d) i (siteForm_integrable h i hφ) hj ?_
  intro x
  let ψ := fun y => φ (Function.update x i y)
  have ht : PeriodicTest ψ := joint_update hφ x i
  have hp (j) (_ : j ∈ Finset.univ) :
      Integrable (fun y => h.field j y * cellPartial j ψ y) (torusVolume d) :=
    (ht.partial j).integrable_mul_right ((h.field_top j).integrable (by simp))
  have he := h.parts ψ ht
  rw [← integral_const_mul,← integral_finset_sum _ hp,
    ← integral_sub (ht.integrable.const_mul _) (integrable_finset_sum _ hp)] at he
  simpa only [siteForm,ψ,joint_update_partial hφ,Function.update_self,mul_comm] using he.symm

/-- The corresponding expression for a density with weak derivatives. -/
noncomputable def siteFlux (h : TorusMultiplier k) (i : Fin N)
    (b : SpaceTime N d → ℝ) (v : Population N d T) (z : SpaceTime N d) : ℝ :=
  v.p z * b z * (∫ x, k x ∂torusVolume d) - ∑ j, pairing i j b v z * h.field j (z.2 i)

theorem siteField_top (h : TorusMultiplier k) (T : ℝ) (i : Fin N) (j : Fin d) :
    MemLp (fun z => h.field j (z.2 i)) ∞ (region N d T) := by
  apply h.field_lift (X := fun z : SpaceTime N d => z.2 i) (by fun_prop)
  intro P ha
  exact Measure.quasiMeasurePreserving_snd.ae
    ((measurePreserving_eval (fun _ : Fin N => torusVolume d) i).quasiMeasurePreserving.ae
      (ae_restrict_of_ae ha))

theorem siteFlux_integrand (h : TorusMultiplier k) (i : Fin N)
    (hb : MovingConfiguration b) (T : ℝ) : Integrand (siteFlux (T := T) h i b) :=
  ((Integrand.density.mul (moving_top T hb)).mul (memLp_top_const _)).sub
    (Integrand.sum _ fun j => (pairing_integrand T i j hb).mul
      (siteField_top h T i j))

theorem siteFlux_integral (h : TorusMultiplier k) (hm : Measurable k)
    (hp : ∀ a : Fin d → ℤ, Function.Periodic k (fun i => (a i : ℝ)))
    (hv : v.FiniteCost) (hg : Gradient v) (i : Fin N) (hb : MovingConfiguration b) :
    (∫ z, siteFlux h i b v z ∂region N d T) =
      ∫ z, v.p z * (b z * k (z.2 i)) ∂region N d T := by
  have hi : Integrable (fun z => v.p z * b z) (region N d T) :=
    v.mass.mul_of_top_left (moving_top T hb)
  have hj (j) (_ : j ∈ Finset.univ) :
      Integrable (fun z => pairing i j b v z * h.field j (z.2 i)) (region N d T) :=
    ((pairing_integrand T i j hb).integrable v).mul_of_top_left
      (siteField_top h T i j)
  unfold siteFlux
  rw [integral_sub (hi.mul_const _) (integrable_finset_sum _ hj),integral_mul_const,
    integral_finset_sum _ hj,site_action hv hg le_rfl hm hp h i hb]

end Existence

end JabinWang
