import JabinWang.ExistenceRelative
import JabinWang.ExistenceSystem
import JabinWang.KernelDrift

/-!
# Identifying entropy production on every initial interval
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {N d : ℕ} {T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace System
variable (L : System d E)
  {v : Population N d T}

theorem kernel_divergence (hv : v.FiniteCost) (hg : Gradient v) (hs : s ≤ T) :
    kernelParticleDivergence (law v s) L.κ =
      -(∑ k, ∫ z, v.w k z * (L.production N T).U k z ∂region N d s) := by
  rw [Fintype.sum_prod_type]
  simp only [kernelParticleDivergence, divergence_action hv hg hs L.split, Finset.sum_neg_distrib,
    production]

theorem production_prefix (hv : v.FiniteCost) (hg : Gradient v) (hs : s ≤ T) :
    (∫ r in Ioc 0 s, slice (base N d) ((L.production N T).value v) r) =
      (∫ z, liftSum N (fun _ => L.f) z ∂law v s) + kernelParticleDivergence (law v s) L.κ +
      L.σ * ∑ k, ∫ z, v.I k z ∂region N d s := by
  let A := L.production N T
  have hl := region_le N d hs
  have hi := (A.integrable hv).mono_measure hl
  have hf : Integrable (fun z => v.p z * A.f z) (region N d s) :=
    (v.mass.mul_of_top_left A.divergence).mono_measure hl
  have hw (k) (_ : k ∈ Finset.univ) :
      Integrable (fun z => v.w k z * A.U k z) (region N d s) :=
    ((v.current k).mul_of_top_left (A.potential k)).mono_measure hl
  have ha (k) (_ : k ∈ Finset.univ) := (hv.action k).mono_measure hl
  have hd : Integrable (fun z => v.p z * A.f z - ∑ k, v.w k z * A.U k z) (region N d s) :=
    hf.sub (integrable_finset_sum _ hw)
  have hj : Integrable (fun z => A.σ * ∑ k, v.I k z) (region N d s) :=
    (integrable_finset_sum _ ha).const_mul _
  rw [L.kernel_divergence hv hg hs, integral_law]
  refine (integral_prod _ hi).symm.trans ?_
  unfold Production.value
  rw [integral_add hd hj, integral_sub hf (integrable_finset_sum _ hw), integral_const_mul,
    integral_finset_sum _ hw, integral_finset_sum _ ha, sub_eq_add_neg]
  rfl

end System

end JabinWang.Existence
